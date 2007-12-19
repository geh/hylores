module HyLoRes.Core.SMP ( runHyLoRes_smp )

where

import Control.Concurrent

import Control.Monad        ( forM, liftM )

import Data.Array

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.SelFunction ( SelFunc, fromSelFuncString )

import qualified HyLoRes.ClauseSet.Subsumption.SubsumptionTrie as ST

import HyLoRes.Statistics ( StatsValues )

import HyLoRes.Core.Worker.Base ( Result(..) )

import HyLoRes.Core.SMP.Base       ( ChWorkerToMain )
import HyLoRes.Core.SMP.Worker     ( WorkerChans(..), runWorker )
import HyLoRes.Core.SMP.Dispatcher ( DispatcherChans (..), runDispatcher )
import HyLoRes.Core.SMP.Subsumer   ( Channels (..), runSubsumer )

import qualified HyLoRes.Core.SMP.Worker   as WK
import qualified HyLoRes.Core.SMP.Subsumer as SS

import HyLoRes.Core.GivenClauseAlg ( solve )

import HyLoRes.Config               ( Params(..))
import HyLoRes.FrontEnd.CommandLine ( CmdLineParams(..), configureStats )


runHyLoRes_smp :: [BasicClause]
               -> Params
               -> CmdLineParams
               -> IO (Result, Maybe [StatsValues])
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


connectParts :: Int
             -> SelFunc
             -> [BasicClause]
             -> Params
             -> IO StatsValues
             -> IO ([(ThreadId,StatsValues)],ThreadId,ThreadId,ChWorkerToMain)
connectParts n sf input_clauses p build_stats =
    do chanToMain <- newChan
       --
       let maxWId = fromIntegral (n - 1)
       --
       d2w <- listArray (0, maxWId) `liftM` sequence [newChan | _ <- [1..n]]
       w2d <- newChan
       d2s <- newChan
       s2d <- newChan
       --
       wIds <- forM (indices d2w) $ \i -> do
          stats <- build_stats
          --
          let chans = WC {toMain         = chanToMain,
                          WK.fromDispatcher = d2w ! i,
                          WK.toDispatcher   = w2d}
          --
          threadId <- forkIO $ runWorker p chans i sf stats solve

          return (threadId, stats)
       --
       let dc = DC{dtoMain           = chanToMain,
                   toWorkers         = d2w,
                   fromWorkers       = w2d,
                   toSubsumer        = d2s,
                   fromSubsumer      = s2d}
       let sch = CH{SS.fromDispatcher = d2s,
                    SS.toDispatcher   = s2d}
       dId  <- forkIO $ runDispatcher dc (loggerCfg p) sf input_clauses
       sId  <- forkIO $ runSubsumer sch (loggerCfg p) ST.empty
       --
       return (wIds, dId, sId, chanToMain)
