{-# OPTIONS_GHC -fglasgow-exts #-}
----------------------------------------------------
--                                                --
-- HyLoRes.Core.Monad:                            --
-- HyLoRes' monad                                 --
--                                                --
----------------------------------------------------

{-
Copyright (C) HyLoRes 2002-2007 - See AUTHORS file

This program is free software; you can redistribute it and/or
modify it under the terms of the GNU General Public License
as published by the Free Software Foundation; either version 2
of the License, or (at your option) any later version.

This program is distributed in the hope that it will be useful,
but WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
GNU General Public License for more details.

You should have received a copy of the GNU General Public License
along with this program; if not, write to the Free Software
Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA  02111-1307,
USA.
-}

module HyLoRes.Core.Monad (
    -- Types
    HLRMonad, runHLR, MsgsToMain,

    -- liftings
    liftClauseSet,

    -- Params
    Params(..), param, params,

    -- Cycle count
    CycleCount, cycleCount, incCycleCount,

    -- Output
    mOut,

    -- Solve
    solve,

    Result(..)
) where

import Control.Monad        ( liftM , forM)
import Control.Monad.Trans  ( MonadIO, lift, liftIO )
import Control.Monad.Reader ( ReaderT, runReaderT, ask )
import Control.Monad.State  ( StateT,  evalStateT, get, modify )

import HyLoRes.Clause.BasicClause  ( BasicClause, singletonClause )

import HyLoRes.Formula.AdmLPO ( AdmLPO )
import HyLoRes.Formula ( IsOrdering )

import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.ClauseSet          ( CSRecord, initialClauseSetFor )

import HyLoRes.Core.Worker
import HyLoRes.Core.Dispatcher
import HyLoRes.Statistics ( StatisticsT, runStatisticsT,
                            MonadStatistics, StatsValues )

import Control.Concurrent
import Control.Concurrent.Chan

import Data.Array

{-----------------------------------------------}
{- Params --------------------------------------}
{-----------------------------------------------}

data Params = P{
               mustLogState  :: Bool,   -- Log clause set during computing?
               mustLogRules  :: Bool,   -- Log Rules during computing?
               clausesOrd    :: String, -- Ordering criteria for Clauses
               timeoutVal    :: Int,    -- Timeout in seconds
               actModal      :: Bool,   -- Modal Formulas in Input?
               actHybr       :: Bool    -- Hybrid Formulas in Input?
              }



type CycleCount = Int -- Used for picking the oldest clause as given

type MsgsToMain    cmp     = Chan (Result cmp)

{------------------------------------------------------------}
{-- The HLR Monad -------------------------------------------}
{------------------------------------------------------------}


newtype HLRMonad cmp a = HLR{unHLR :: StateT  CycleCount    (
                                      StateT (CSRecord cmp) (
                                      ReaderT Params        (
                                      StatisticsT
                                      IO))) a}

                         deriving (Functor, Monad, MonadIO, MonadStatistics)


runHLR :: IsOrdering cmp
       =>Params -> SelFunc cmp -> StatsValues ->  HLRMonad cmp a -> IO a
runHLR p sf s =  (`runStatisticsT` s)
                              . (`runReaderT` p)
                              . evalClauseSetT
                              . (`evalStateT` 0)        
                              . unHLR                                                  
    where evalClauseSetT = initialClauseSetFor (clausesOrd p) sf evalStateT


solve :: IsOrdering cmp => [BasicClause cmp] -> SelFunc cmp -> HLRMonad cmp (Result cmp)
solve inputClauses sf = do chanToMain  <- liftIO newChan;
                           (wIds, dId) <- crearTodo 5 chanToMain sf inputClauses;
    	                   liftIO . putStr $ "antes del read";
              		       msg <- liftIO $ readChan chanToMain;
                           forM (dId:wIds) $ \threadId ->
                                liftIO . killThread $ threadId
                           return msg;

liftClauseSet :: StateT (CSRecord cmp) (ReaderT Params (StatisticsT IO)) a
              -> HLRMonad cmp a
liftClauseSet = HLR . lift

cycleCount :: HLRMonad cmp CycleCount
cycleCount = HLR get

incCycleCount :: HLRMonad cmp ()
incCycleCount = HLR $ modify (1 +)


params :: HLRMonad cmp Params
params = HLR (lift . lift $ ask)

param :: (Params -> a) -> HLRMonad cmp a
param f = f `liftM` params

mOut :: String -> HLRMonad cmp ()
mOut = HLR . liftIO . putStr

crearTodo :: IsOrdering cmp => Int -> MsgsToMain cmp -> SelFunc cmp -> [BasicClause cmp] -> HLRMonad cmp ([ThreadId], ThreadId)
crearTodo  n chan sf inputClauses =
    do cs   <- sequence [liftIO $ newChan | _ <- [1..n]]
       c2s  <- sequence [liftIO $ newChan | _ <- [1..n]]
       a1   <- return (listArray (0, n-1) cs)
       a2   <- return (listArray (0, n-1) c2s)
       wIds <- forM (indices a1) $ \i ->
          liftIO (forkIO $ runReaderT (workerLoop sf ) ( WD {toMain = chan,
                                              fromDispatcher = (a1 ! i),
                                              toDispatcher = (a2 ! i)}))
       dId  <- liftIO (forkIO $ evalStateT (runReaderT (dispatcherLoop sf) 
                                               DD{dtoMain  = chan,
                                                  toWorkers = a1,
                                                  fromWorkers = a2})
                                   inputClauses)
       return (wIds, dId)
