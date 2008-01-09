{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Core.SMP.Worker(
    Worker, WorkerId,

    WorkerChans(..),

    runWorker,

    param, params, channels, channel, workerId,

    cycleCount, incCycleCount,

    liftClauseSet,

    getDirective, unsatDetected, postProcessNew
)

where

import Prelude hiding ( log )

import Control.Concurrent.Chan
import Control.Monad.State
import Control.Monad.Reader

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.SelFunction ( SelFunc )

import qualified HyLoRes.ClauseSet as CS

import HyLoRes.Core.Worker.Base ( Result(..), CycleCount, Directive(..) )

import HyLoRes.Core.SMP.Base ( WorkerId,
                               ChWorkerToMain,
                               ChWorkerToDispatcher, MsgWorkerToDispatcher(..),
                               ChDispatcherToWorker, MsgDispatcherToWorker(..) )

import HyLoRes.ClauseSet.InUse (InUseClauseSet, allClauses)

import HyLoRes.Config ( Params (..) )

import HyLoRes.Logger ( MonadLogger, LoggerT, runLoggerT, log, LoggerEvent(..) )

import HyLoRes.Statistics ( StatisticsT, runStatisticsT,
                            MonadStatistics, StatsValues )

data WorkerChans = WC {toMain         :: ChWorkerToMain,
                       fromDispatcher :: ChDispatcherToWorker,
                       toDispatcher   :: ChWorkerToDispatcher}

newtype Worker a = WR {unWR :: ReaderT Params      (
                               ReaderT WorkerChans (
                               ReaderT WorkerId    (
                               LoggerT             (
                               StatisticsT         (
                               StateT ClausesSize  (
                               StateT CycleCount   (
                               StateT CS.CSRecord
                               IO))))))) a}
                         deriving (Functor, Monad, MonadIO,
                                   MonadStatistics, MonadLogger)

type ClausesSize = Int -- Used to calculate the number of clauses removed from
                       -- from Clauses on each cycle (because of ParUnit, this
                       -- can be arbitrarly large)

readFromDispatcher :: Bool -> Worker MsgDispatcherToWorker
readFromDispatcher ok_to_block =
    do chans     <- channels
       emptyChan <- liftIO $ isEmptyChan (fromDispatcher chans)
       if (ok_to_block || not emptyChan)
           then liftIO $ readChan (fromDispatcher chans)
           else return $ D2W_CLAUSES []

sendToDispatcher :: Int -> [BasicClause] -> Worker ()
sendToDispatcher processed new =
    do chans <- channels
       liftIO $ writeChan (toDispatcher chans) (NEW processed new)

sendInUseToDispatcher :: InUseClauseSet -> Worker ()
sendInUseToDispatcher inUse =
    do chans <- channels
       liftIO $ writeChan (toDispatcher chans) (INUSE (allClauses inUse))

sendToMain :: Result -> Worker ()
sendToMain result = do chans <- channels
                       liftIO $ writeChan (toMain chans) result

runWorker :: Worker a
          -> WorkerChans
          -> WorkerId
          -> Params
          -> SelFunc
          -> StatsValues
          -> IO a
runWorker w wc wId p sf s =  evalClauseSetT
                        . (`evalStateT` 0)
                        . (`evalStateT` 0)
                        . (`runStatisticsT` s)
                        . (`runLoggerT` (logPref, loggerCfg p))
                        . (`runReaderT` wId)
                        . (`runReaderT` wc)
                        . (`runReaderT` p)
                        . unWR $ w
    where evalClauseSetT = CS.initialClauseSetFor (clausesOrd p) sf evalStateT
          logPref        = concat ["[", show wId, "]: "]


liftClauseSet :: StateT CS.CSRecord IO a  -> Worker a
liftClauseSet = WR . lift . lift . lift . lift . lift . lift . lift


cycleCount :: Worker CycleCount
cycleCount = WR  (lift . lift . lift . lift . lift . lift $ get)

incCycleCount :: Worker ()
incCycleCount = WR (lift . lift . lift . lift . lift . lift $ modify (1 +))

savedClausesSize :: Worker ClausesSize
savedClausesSize = WR (lift . lift . lift . lift . lift $ get)

resetSavedClausesSize :: Int -> Worker ()
resetSavedClausesSize num_new_cls = do s <- liftClauseSet $ CS.getClausesSize
                                       WR $ liftSCS (put $ s + num_new_cls)
    where liftSCS = lift . lift . lift . lift . lift

params :: Worker Params
params = WR ask

param :: (Params -> a) -> Worker a
param f = f `liftM` params

getDirective :: Worker Directive
getDirective = do ok_to_block   <- liftClauseSet CS.nothingInClauses
                  msg_from_disp <- readFromDispatcher ok_to_block
                  case msg_from_disp of
                    GET_INUSE ->
                        do in_use <- liftClauseSet CS.getInUse
                           sendInUseToDispatcher in_use
                           return Abort
                    --
                    D2W_CLAUSES new_clauses ->
                        do  -- we reset the saved clauses size, taking into
                            -- into account the number of new clauses. this
                            -- value is later used during postprocessing to
                            -- infer the number of clauses actually processed
                            resetSavedClausesSize (length new_clauses)
                            return $ Continue new_clauses

unsatDetected :: Worker ()
unsatDetected = sendToMain UNSAT

postProcessNew :: Worker ()
postProcessNew =
    do new <- liftClauseSet CS.getNew
       log L_Comm $ concat ["New : ", show new]
       --
       newSize <- liftClauseSet CS.getClausesSize
       log L_Comm $ concat ["New Size : ", show newSize]
       --
       clauses_size_on_start <- savedClausesSize
       current_clauses_size  <- liftClauseSet CS.getClausesSize
       let processed_clauses = clauses_size_on_start - current_clauses_size
       --
       sendToDispatcher processed_clauses new
       --
       liftClauseSet CS.emptyNew

channels :: Worker WorkerChans
channels = WR (lift ask)

channel :: (WorkerChans -> a) -> Worker a
channel f = f `liftM` channels

workerId :: Worker WorkerId
workerId = WR $ (lift . lift) ask
