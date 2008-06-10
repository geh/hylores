module HyLoRes.Core.SMP ( runHyLoRes )

where

import Control.Concurrent

import Control.Monad

import Data.Array
import Data.Foldable ( foldMap )

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.SelFunction ( SelFunc, fromSelFuncString )

import qualified HyLoRes.Subsumption.STMSubsumptionTrie as ST

import HyLo.Signature ( getSignature )

import HyLoRes.Statistics ( StatsValues )

import HyLoRes.Core.Worker.Base ( Result(..) )

import HyLoRes.Core.SMP.Base       ( ChWorkerToMain )
import HyLoRes.Core.SMP.Worker     ( WorkerChans(..) )
import HyLoRes.Core.SMP.Dispatcher ( DispatcherChans (..), runDispatcher )
import HyLoRes.Core.SMP.Subsumer   ( Channels (..), runSubsumer )

import qualified HyLoRes.Core.SMP.Worker   as WK
import qualified HyLoRes.Core.SMP.Subsumer as SS

import HyLoRes.Core.Worker ( runSMP )

import HyLoRes.Core.GivenClauseAlg ( solve )

import HyLoRes.Config               ( Params(..))
import HyLoRes.FrontEnd.CommandLine ( CmdLineParams(..), configureStats )

import HyLoRes.Util.Timeout ( TimeoutSignal )


import Control.Concurrent.STM


runHyLoRes :: Int    -- number of workers
           -> [BasicClause]
           -> Params
           -> CmdLineParams
           -> TimeoutSignal
           -> IO (Result, [StatsValues])
runHyLoRes num_workers input_clauses params clp timeout_signal =
    do (wIds, dId, sId, c) <- connectParts num_workers
                                           (fromSelFuncString $ selFuncStr clp)
                                           input_clauses
                                           params
                                           (configureStats clp)
                                           timeout_signal
       --
       result <- readChan c
       --
       let all_thread_ids = dId: sId : map fst wIds
       forM all_thread_ids $ \threadId ->
            killThread threadId
        --
       return (result, map snd wIds);


connectParts :: Int
             -> SelFunc
             -> [BasicClause]
             -> Params
             -> IO StatsValues
             -> TimeoutSignal
             -> IO ([(ThreadId,StatsValues)],ThreadId,ThreadId,ChWorkerToMain)
connectParts n sf input_clauses p build_stats timeout_signal =
    do chanToMain <- newChan
       --
       let maxWId = fromIntegral (n - 1)
       --
       d2w <- listArray (0, maxWId) `liftM` sequence [newChan | _ <- [1 .. n]]
       w2d <- newChan
       d2s <- newChan
       s2d <- newChan
       --
       wIds <- forM (indices d2w) $ \i -> do
          stats <- build_stats
          --
          let chans = WC {toMain            = chanToMain,
                          WK.fromDispatcher = d2w ! i,
                          WK.toDispatcher   = w2d}
          --
          let input_sig = foldMap getSignature input_clauses
          let worker_action = solve input_sig >> return ()
          threadId <- forkIO $ runSMP worker_action chans i p stats
          return (threadId, stats)
       --
       let dc = DC{dtoMain           = chanToMain,
                   toWorkers         = d2w,
                   fromWorkers       = w2d,
                   toSubsumer        = d2s,
                   fromSubsumer      = s2d}
       let sch = CH{SS.fromDispatcher = d2s,
                    SS.toDispatcher   = s2d}
       dId  <- forkIO $ runDispatcher dc (loggerCfg p) sf input_clauses timeout_signal
       trie <- newTVarIO ST.empty
       sId  <- forkIO $ runSubsumer sch (loggerCfg p) trie
       --
       return (wIds, dId, sId, chanToMain)
