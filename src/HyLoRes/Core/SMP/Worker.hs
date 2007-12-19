{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Core.SMP.Worker(
    Worker,

    WorkerChans(..),

    runWorker,

    param, params, channels, channel, workerId,

    CycleCount, cycleCount, incCycleCount,

    liftClauseSet,

    readFromDispatcher, sendToDispatcher, sendToMain, sendInUseToDispatcher
)

where

import Control.Concurrent.Chan
import Control.Monad.State
import Control.Monad.Reader

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.SelFunction ( SelFunc )

import HyLoRes.Core.Worker.Base ( Result(..) )

import HyLoRes.Core.SMP.Base ( WorkerId,
                               ChWorkerToMain,
                               ChWorkerToDispatcher, MsgWorkerToDispatcher(..),
                               ChDispatcherToWorker, MsgDispatcherToWorker(..) )

import HyLoRes.ClauseSet       ( CSRecord, initialClauseSetFor )
import HyLoRes.ClauseSet.InUse (InUseClauseSet, allClauses)

import HyLoRes.Config ( Params (..) )

import HyLoRes.Logger ( MonadLogger, LoggerT, runLoggerT )

import HyLoRes.Statistics ( StatisticsT, runStatisticsT,
                            MonadStatistics, StatsValues )

type CycleCount = Int -- Used for picking the oldest clause as given

data WorkerChans = WC {toMain         :: ChWorkerToMain,
                       fromDispatcher :: ChDispatcherToWorker,
                       toDispatcher   :: ChWorkerToDispatcher}

newtype Worker a = WR {unWR :: ReaderT Params      (
                               ReaderT WorkerChans (
                               ReaderT WorkerId    (
                               LoggerT             (
                               StatisticsT         (
                               StateT CycleCount   (
                               StateT CSRecord
                               IO)))))) a}
                         deriving (Functor, Monad, MonadIO,
                                   MonadStatistics, MonadLogger)

readFromDispatcher :: Bool -> Worker MsgDispatcherToWorker
readFromDispatcher block =
    do chans     <- channels
       emptyChan <- liftIO $ isEmptyChan (fromDispatcher chans)
       if (block || not emptyChan)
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

runWorker :: Params
          -> WorkerChans
          -> WorkerId
          -> SelFunc
          -> StatsValues
          -> Worker a
          -> IO a
runWorker p wc wId sf s =  evalClauseSetT
                        . (`evalStateT` 0)
                        . (`runStatisticsT` s)
                        . (`runLoggerT` (logPref, loggerCfg p))
                        . (`runReaderT` wId)
                        . (`runReaderT` wc)
                        . (`runReaderT` p)
                        . unWR
    where evalClauseSetT = initialClauseSetFor (clausesOrd p) sf evalStateT
          logPref        = concat ["[", show wId, "]: "]


liftClauseSet :: StateT CSRecord IO a  -> Worker a
liftClauseSet = WR . lift . lift . lift . lift . lift . lift


cycleCount :: Worker CycleCount
cycleCount = WR  (lift . lift . lift . lift . lift $ get)

incCycleCount :: Worker ()
incCycleCount = WR (lift . lift . lift . lift . lift $ modify (1 +))


params :: Worker Params
params = WR ask

param :: (Params -> a) -> Worker a
param f = f `liftM` params


channels :: Worker WorkerChans
channels = WR (lift ask)

channel :: (WorkerChans -> a) -> Worker a
channel f = f `liftM` channels

workerId :: Worker WorkerId
workerId = WR $ (lift . lift) ask
