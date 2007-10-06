{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Core.Worker(
    Worker,

    WorkerChans(..), MsgsToMain,

    Result(..) ,

    runWorker,

    param, params, channels, channel,

    CycleCount, cycleCount, incCycleCount,

    liftClauseSet,

    readFromDispatcher, sendToDispatcher, sendToMain,

    mOut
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

import HyLoRes.Config ( Params (..) )

import HyLoRes.Statistics ( StatisticsT, runStatisticsT,
                            MonadStatistics, StatsValues )


type MsgsToMain         cmp = Chan (Result cmp)
type MsgsFromDispatcher cmp = Chan ([FullClause cmp (At Nom Opaque)],
                                    [FullClause cmp (At Nom Opaque)])
type MsgsToDispatcher   cmp = Chan (Int, [BasicClause cmp])

type CycleCount = Int -- Used for picking the oldest clause as given

type WorkerId   = Int

data Result cmp = SAT (HerbrandModel cmp) | UNSAT | TIMEOUT

data WorkerChans cmp = WC {toMain         :: MsgsToMain cmp,
                           fromDispatcher :: MsgsFromDispatcher cmp,
                           toDispatcher   :: MsgsToDispatcher cmp}

newtype Worker cmp a = WR {unWR :: ReaderT Params             (
                                   ReaderT (WorkerChans cmp ) (
                                   ReaderT WorkerId           (
                                   StatisticsT                (
                                   StateT  CycleCount         (
                                   StateT (CSRecord cmp)
                                   IO))))) a}
                         deriving (Functor, Monad, MonadIO, MonadStatistics)

readFromDispatcher :: IsOrdering cmp => Bool -> Worker cmp ([FullClause cmp (At Nom Opaque)], [FullClause cmp (At Nom Opaque)])
readFromDispatcher block =  do chans <- channels
                               emptyChan <- liftIO $ isEmptyChan (fromDispatcher
                                                                  chans)
                               if (block || not emptyChan)
                                 then do cls <- liftIO $ readChan (fromDispatcher chans)
                                         return cls
                                 else return ([],[]);

sendToDispatcher :: IsOrdering cmp => [BasicClause cmp] -> Worker cmp ()
sendToDispatcher new = do chans <- channels
                          liftIO $ writeChan (toDispatcher chans) (1, new)

sendToMain :: Result cmp -> Worker cmp ()
sendToMain result = do liftIO $ print "------------------- sendToMain ---------------"
                       chans <- channels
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
                     . (`evalStateT`     0)
                     . (`runStatisticsT` s)
                     . (`runReaderT`    wId)
                     . (`runReaderT`    wc)
                     . (`runReaderT`     p)
                     . unWR
    where evalClauseSetT = initialClauseSetFor (clausesOrd p) sf evalStateT


liftClauseSet :: StateT (CSRecord cmp) IO a  -> Worker cmp a
liftClauseSet = WR . lift . lift . lift . lift . lift


cycleCount :: Worker cmp CycleCount
cycleCount = WR  (lift . lift . lift . lift $ get)

incCycleCount :: Worker cmp ()
incCycleCount = WR (lift . lift . lift . lift $ modify (1 +))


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

mOut :: String -> Worker cmp ()
mOut msg = do
             wId <- workerId
             liftIO $ putStr "["
             liftIO $ putStr (show wId)
             liftIO $ putStr "] "
             liftIO $ putStr msg

