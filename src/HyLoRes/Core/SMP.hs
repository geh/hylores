module HyLoRes.Core.SMP ( runHyLoRes_smp )

where

import Control.Concurrent

import Control.Monad        ( forM, liftM )

import Data.Array

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.SelFunction ( SelFunc, fromSelFuncString )

import HyLoRes.Formula.AdmLPO ( AdmLPO )
import HyLoRes.AdmOrdering    ( IsAdmOrdering )

import qualified HyLoRes.ClauseSet.Subsumption.SubsumptionTrie as ST

import HyLoRes.Statistics ( StatsValues )

import HyLoRes.Core.Worker     ( MsgsToMain, WorkerChans(..), Result(..),
                                 runWorker )
import qualified HyLoRes.Core.Worker as WK

import HyLoRes.Core.Dispatcher ( DispatcherChans (..), runDispatcher )

import HyLoRes.Core.Subsumer   ( Channels (..), runSubsumer )

import qualified HyLoRes.Core.Subsumer as SS
import HyLoRes.Core.GivenClauseAlg ( solve )

import HyLoRes.Config               ( Params(..))
import HyLoRes.FrontEnd.CommandLine ( CmdLineParams(..), configureStats )


runHyLoRes_smp :: [BasicClause AdmLPO]
           -> Params
           -> CmdLineParams
           -> IO (Result AdmLPO, Maybe [StatsValues])
runHyLoRes_smp input_clauses params clp =
    do (wIds, dId, sId, c) <- connectParts (workerCount clp)
                                           (fromSelFuncString $ selFuncStr clp)
                                           input_clauses
                                           params
                                           (configureStats clp)
       --
       result <- readChan c
       --
       let all_thread_ids = dId: sId : map fst wIds
       forM all_thread_ids $ \threadId ->
            killThread threadId
        --
       return (result, Just $ map snd wIds);


connectParts :: IsAdmOrdering cmp
             => Int
             -> SelFunc cmp
             -> [BasicClause cmp]
             -> Params
             -> IO StatsValues
             -> IO ([(ThreadId,StatsValues)], ThreadId, ThreadId, MsgsToMain cmp)
connectParts n sf input_clauses p build_stats =
    do chanToMain <- newChan
       --
       d2w <- listArray (0, n-1) `liftM` sequence [newChan | _ <- [1..n]]
       w2d <- newChan
       wr2d <- newChan
       d2s <- newChan
       s2d <- newChan
       --
       wIds <- forM (indices d2w) $ \i -> do
          stats <- build_stats
          --
          let chans = WC {toMain         = chanToMain,
                          WK.fromDispatcher = d2w ! i,
                          WK.toDispatcher   = w2d,
                          WK.resultToDispatcher = wr2d}
          --
          threadId <- forkIO $ runWorker p chans i sf stats solve

          return (threadId, stats)
       --
       let dc = DC{dtoMain           = chanToMain,
                   toWorkers         = d2w,
                   fromWorkers       = w2d,
                   fromWorkersResult = wr2d,
                   toSubsumer        = d2s,
                   fromSubsumer      = s2d}
       let sch = CH{SS.fromDispatcher = d2s,
                    SS.toDispatcher   = s2d}
       dId  <- forkIO $ runDispatcher dc (loggerCfg p) sf input_clauses
       sId  <- forkIO $ runSubsumer sch (loggerCfg p) ST.empty
       --
       return (wIds, dId, sId, chanToMain)
