module HyLoRes.Core.SMP ( runHyLoRes_smp )

where

import Control.Concurrent

import Control.Monad        ( forM, liftM )
import Control.Monad.Reader ( ReaderT, runReaderT )
import Control.Monad.State  ( evalStateT )

import Data.Array

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.SelFunction ( SelFunc, fromSelFuncString )

import HyLoRes.Formula.AdmLPO ( AdmLPO )
import HyLoRes.AdmOrdering    ( IsAdmOrdering )

import HyLoRes.Formula.Rep ( emptyFR )

import HyLoRes.Statistics ( StatsValues )

import HyLoRes.Core.Worker     ( MsgsToMain, WorkerChans(..), Result(..),
                                 runWorker )
import HyLoRes.Core.Dispatcher ( DispatcherChans (..), dispatcherLoop )

import HyLoRes.Core.GivenClauseAlg ( solve )

import HyLoRes.Config               ( Params(..))
import HyLoRes.FrontEnd.CommandLine ( CmdLineParams(..), configureStats )


runHyLoRes_smp :: [BasicClause AdmLPO]
           -> Params
           -> CmdLineParams
           -> IO (Result AdmLPO, Maybe [StatsValues])
runHyLoRes_smp input_clauses params clp =
    do (wIds, dId, c) <- connectParts (workerCount clp)
                                      (fromSelFuncString $ selFuncStr clp)
                                      input_clauses
                                      params
                                      (configureStats clp)
       --
       result <- readChan c
       --
       let all_thread_ids = dId: map fst wIds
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
             -> IO ([(ThreadId,StatsValues)], ThreadId, MsgsToMain cmp)
connectParts n sf input_clauses p build_stats =
    do chanToMain <- newChan
       --
       d2w <- listArray (0, n-1) `liftM` sequence [newChan | _ <- [1..n]]
       w2d <- newChan
       --
       wIds <- forM (indices d2w) $ \i -> do
          stats <- build_stats
          --
          let chans = WC {toMain         = chanToMain,
                          fromDispatcher = d2w ! i,
                          toDispatcher   = w2d}
          --
          threadId <- forkIO $ runWorker p chans i sf stats solve
                                                           
          return (threadId, stats)
       --
       dId  <- forkIO . (`evalStateT` emptyFR)
                      . (`evalStateT` 0)
                      . (`evalStateT` input_clauses)
                      . (`runReaderT` n)
                      . (`runReaderT` DC{dtoMain     = chanToMain,
                                         toWorkers   = d2w,
                                         fromWorkers = w2d})

                      $ (dispatcherLoop sf)
       --
       return (wIds, dId, chanToMain)
