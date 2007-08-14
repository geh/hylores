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
    HLRMonad, runHLR,

    -- liftings
    liftClauseSet,

    -- Params
    Params(..), param, params,

    -- Cycle count
    CycleCount, cycleCount, incCycleCount,

    -- Output
    mOut
) where

import Control.Monad        ( liftM )
import Control.Monad.Trans  ( MonadIO, lift, liftIO )
import Control.Monad.Reader ( ReaderT, runReaderT, ask )
import Control.Monad.State  ( StateT,  evalStateT, get, modify )

import HyLoRes.Formula ( IsOrdering )

import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.ClauseSet          ( CSRecord, initialClauseSetFor )


import HyLoRes.Statistics ( Statistics, MonadStatistics(..) )


{-----------------------------------------------}
{- Params --------------------------------------}
{-----------------------------------------------}

data Params = P{
               showLogState :: Bool,    -- Log active/inactive set during computing?
               showLogRules :: Bool,    -- Log Rules during computing?
               showSatSet   :: Bool,    -- Save Saturated Set if satisfiable?
               showOrd      :: String,  -- Ordering criteria for Clauses
               showTimeout  :: Integer, -- Timeout in seconds
               actModal     :: Bool,    -- Modal Formulas in Input?
               actUniv      :: Bool,    -- Universal Formulas in Input?
               actHybr      :: Bool,    -- Hybrid Formulas in Input?
               actDown      :: Bool     -- Down Formulas in Input?
              }


type CycleCount = Int -- Used for picking the oldest clause as given


{------------------------------------------------------------}
{-- The HLR Monad -------------------------------------------}
{------------------------------------------------------------}


newtype HLRMonad cmp a = HLR{unHLR :: StateT  CycleCount    (
                                      StateT (CSRecord cmp) (
                                      ReaderT Params        (
                                      ReaderT Statistics
                                      IO))) a}
                         deriving (Functor, Monad, MonadIO)

runHLR :: IsOrdering cmp => Params -> SelFunc cmp -> Statistics -> HLRMonad cmp a -> IO a
runHLR p sf s =  (`runReaderT` s)
               . (`runReaderT` p)
               . evalClauseSetT
               . (`evalStateT` 0)
               . unHLR
    where evalClauseSetT = initialClauseSetFor (showOrd p) sf evalStateT


liftClauseSet :: StateT (CSRecord cmp) (ReaderT Params (ReaderT Statistics IO)) a
              -> HLRMonad cmp a
liftClauseSet = HLR . lift


instance MonadStatistics (HLRMonad cmp) where
    getStats = HLR (lift . lift . lift $ ask)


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
