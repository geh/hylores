{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Core.Worker(
    Worker, WorkerId,

    WorkerChans(..), MsgsToMain, MsgsToDispatcher, MsgsFromDispatcher, ResultToDispatcher,
   
    MsgType(..),

    Result(..) ,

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
import HyLoRes.Clause.FullClause  ( FullClause )
import HyLoRes.Clause.SelFunction ( SelFunc )

import HyLoRes.Formula   ( IsOrdering, At, Nom, Opaque )
import HyLoRes.ModelGen  ( HerbrandModel )
import HyLoRes.ClauseSet ( CSRecord, initialClauseSetFor )
import HyLoRes.ClauseSet.InUse  (InUseClauseSet, allClauses)  

import HyLoRes.Config ( Params (..) )

import HyLoRes.Logger ( MonadLogger, LoggerT, runLoggerT )

import HyLoRes.Statistics ( StatisticsT, runStatisticsT,
                            MonadStatistics, StatsValues )


type MsgsToMain         cmp = Chan (Result cmp)
type MsgsFromDispatcher cmp = Chan (MsgType, [FullClause cmp (At Nom Opaque)])
type MsgsToDispatcher   cmp = Chan (Int, [BasicClause cmp])
type ResultToDispatcher cmp = Chan ([FullClause cmp (At Nom Opaque)])

type CycleCount = Int -- Used for picking the oldest clause as given

type WorkerId   = Int

data MsgType = CLAUSES | GET_INUSE

data Result cmp = SAT (HerbrandModel cmp) | UNSAT | TIMEOUT

data WorkerChans cmp = WC {toMain             :: MsgsToMain cmp,
                           fromDispatcher     :: MsgsFromDispatcher cmp,
                           resultToDispatcher :: ResultToDispatcher cmp,
                           toDispatcher       :: MsgsToDispatcher cmp}

newtype Worker cmp a = WR {unWR :: ReaderT Params             (
                                   ReaderT (WorkerChans cmp ) (
                                   ReaderT WorkerId           (
                                   LoggerT                    (
                                   StatisticsT                (
                                   StateT  CycleCount         (
                                   StateT (CSRecord cmp)
                                   IO)))))) a}
                         deriving (Functor, Monad, MonadIO,
                                   MonadStatistics, MonadLogger)

readFromDispatcher :: IsOrdering cmp
                   => Bool
                   -> Worker cmp (MsgType, [FullClause cmp (At Nom Opaque)])
readFromDispatcher block =
    do chans     <- channels
       emptyChan <- liftIO $ isEmptyChan (fromDispatcher chans)
       if (block || not emptyChan)
           then do (msgType, cls) <- liftIO $ readChan (fromDispatcher chans)
                   return (msgType, cls)
           else return (CLAUSES, [])

sendToDispatcher :: IsOrdering cmp => Int -> [BasicClause cmp] -> Worker cmp ()
sendToDispatcher processed new = do chans <- channels
                                    liftIO $ writeChan (toDispatcher chans) (processed, new)

sendInUseToDispatcher :: IsOrdering cmp => InUseClauseSet cmp -> Worker cmp ()
sendInUseToDispatcher inUse = do chans <- channels
                                 liftIO $ writeChan (resultToDispatcher chans) (allClauses inUse)

sendToMain :: Result cmp -> Worker cmp ()
sendToMain result = do chans <- channels
                       liftIO $ writeChan (toMain chans) result

runWorker :: IsOrdering cmp
          => Params
          -> WorkerChans cmp
          -> WorkerId
          -> SelFunc cmp
          -> StatsValues
          -> Worker cmp a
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


liftClauseSet :: StateT (CSRecord cmp) IO a  -> Worker cmp a
liftClauseSet = WR . lift . lift . lift . lift . lift . lift


cycleCount :: Worker cmp CycleCount
cycleCount = WR  (lift . lift . lift . lift . lift $ get)

incCycleCount :: Worker cmp ()
incCycleCount = WR (lift . lift . lift . lift . lift $ modify (1 +))


params :: Worker cmp Params
params = WR ask

param :: (Params -> a) -> Worker cmp a
param f = f `liftM` params


channels :: Worker cmp (WorkerChans cmp)
channels = WR (lift ask)

channel :: (WorkerChans cmp -> a) -> Worker cmp a
channel f = f `liftM` channels

workerId :: Worker cmp WorkerId
workerId = WR $ (lift . lift) ask
