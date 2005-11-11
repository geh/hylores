----------------------------------------------------
--                                                --
-- LR.hs:                                         --
-- Code containing the Labeled Resolution monad   --
-- and the treatment of Parameters. For now,      --
-- it also contains the code for subsumption and  --
-- selection of the given clause.                 --
--                                                --
----------------------------------------------------

{-
Copyright (C) HyLoRes 2002-2005
Carlos Areces     - areces@loria.fr      - http://www.loria.fr/~areces
Daniel Gorin      - dgorin@dc.uba.ar
Juan Heguiabehere - juanh@inf.unibz.it - http://www.inf.unibz.it/~juanh/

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

module LR (
    -- Types
    HLRMonadFixed, HLRMonad, 

    -- liftings
    liftStats, liftClauseRep,
    
    -- Params
    Params(P), pshowLogState, pshowLogRules, pshowSatSet, pshowOrd, pshowTimeout, 
    pactModal, pactUniv, pactHybr, pactDown,

    -- State Monadic Functions 
    mshowOrd, mshowCycle,
    mshowLogRules, mshowLogState, mshowSatSet,

    -- Input Flags,
    mactModal, mactHybr, mactUniv, mactDown, 

    -- Monadic Updates,
    mupdateCycle,

    -- Initializing the Monad
    initLR, 

    -- Output
    mOut, mSave,

    --
    mpurgeAll

) where 

import Control.Monad.State

import ClauseRepository(CRRecord, nothingInNew, newToClauses)

import Statistics(Statistics)


{-----------------------------------------------}
{- Params --------------------------------------}
{-----------------------------------------------}

data Params = P{
               pshowLogState :: Bool,    -- Log active/inactive set during computing?
               pshowLogRules :: Bool,    -- Log Rules during computing?
               pshowSatSet   :: Bool,    -- Save Saturated Set if satisfiable?
               pshowOrd      :: String,  -- Ordering criteria for Clauses
               pshowTimeout  :: Integer, -- Timeout in seconds
               pactModal     :: Bool,    -- Modal Formulas in Input?
               pactUniv      :: Bool,    -- Universal Formulas in Input?
               pactHybr      :: Bool,    -- Hybrid Formulas in Input?
               pactDown      :: Bool     -- Down Formulas in Input?
              }

{- Projection Functions ----------------------------------------}

showLogState :: LR -> Bool
showLogRules :: LR -> Bool
showSatSet   :: LR -> Bool
showOrd      :: LR -> String
actModal     :: LR -> Bool
actUniv      :: LR -> Bool
actHybr      :: LR -> Bool
actDown      :: LR -> Bool

showLogState lr  = pshowLogState (lrParams lr) 
showLogRules lr  = pshowLogRules (lrParams lr) 
showSatSet lr    = pshowSatSet (lrParams lr)
showOrd lr       = pshowOrd (lrParams lr) 
actModal lr      = pactModal (lrParams lr) 
actUniv lr       = pactUniv (lrParams lr) 
actHybr lr       = pactHybr (lrParams lr) 
actDown lr       = pactDown (lrParams lr) 


{---------------------------------------------------------------}
{- Structure for Labeled Resolution: LR ------------------------}
{---------------------------------------------------------------}

data LR  = LR{
              lrParams     :: Params,            -- Parameters structure
              lrCycle      :: Int                -- Cycle Count for Selection 
                                                 -- of Old Clause as Given Clause
              }

{------------------------------------------------------------}
{-- Initializing the Monad ----------------------------------}
{------------------------------------------------------------}
              
initLR :: Params -> LR
initLR p = LR{lrParams = p,
              lrCycle = 0}
        
type HLRMonadFixed b a = StateT LR (StateT (CRRecord b) (StateT Statistics IO)) a
type HLRMonad a = forall b . HLRMonadFixed b a


liftStats :: (StateT Statistics IO) a -> HLRMonad a 
liftStats = lift . lift

liftClauseRep :: (StateT (CRRecord b) (StateT Statistics IO)) a -> StateT LR (StateT (CRRecord b) (StateT Statistics IO)) a 
liftClauseRep = lift

{- Monadic versions of the functions in LR -}

mactModal :: HLRMonad Bool
mactHybr  :: HLRMonad Bool
mactUniv  :: HLRMonad Bool
mactDown  :: HLRMonad Bool

mshowLogRules :: HLRMonad Bool
mshowLogState :: HLRMonad Bool
mshowSatSet   :: HLRMonad Bool

-- mactModal = ST(\x -> updateIST (actModal x) x)
mactModal = gets actModal
mactHybr  = gets actHybr
mactUniv  = gets actUniv
mactDown  = gets actDown

mshowLogRules = gets showLogRules
mshowLogState = gets showLogState
mshowSatSet   = gets showSatSet

mshowOrd :: HLRMonad String
mshowOrd = gets showOrd

mshowCycle :: HLRMonad Int
mshowCycle = gets lrCycle

mOut :: String -> HLRMonad ()
mOut = liftIO . putStr

mSave :: String -> HLRMonad ()
mSave _ = return () -- change me!

mupdateCycle :: HLRMonad ()
mupdateCycle = modify (\lr -> lr{lrCycle = (lrCycle lr)+1})

mpurgeAll :: HLRMonad ()
mpurgeAll = do 
                nothingToDo <- liftClauseRep $ nothingInNew
                unless nothingToDo (liftClauseRep newToClauses)
                            
