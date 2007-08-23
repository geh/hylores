{-# OPTIONS_GHC -fglasgow-exts #-}
----------------------------------------------------
--                                                --
-- HyLoRes.Core.Resolve:                          --
-- Implementation of the given clause algorithm   --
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

module HyLoRes.Core.GivenClauseAlg(solve, Result(..)) where

import Control.Monad     ( when, liftM, forM )
import Control.Monad.Fix ( fix )

import HyLoRes.Formula ( IsOrdering, At, Nom, Opaque )

import HyLoRes.Clause.FullClause ( FullClause, doCase, AtFormulaCases(..) )

import qualified HyLoRes.ClauseSet as CS

import HyLoRes.Core.Rule.Base
import HyLoRes.Core.Rule.Definitions

import HyLoRes.AdmOrdering ( IsAdmOrdering )

import qualified HyLoRes.Statistics as Stats

import HyLoRes.Util ( both )

import HyLoRes.Core.Monad
import HyLoRes.FrontEnd.PrettyPrint ( logGivenClause, logState,
                                      logPremiseSubsumption, logSubsumptions)

data Result = SAT | UNSAT | TIMEOUT deriving(Eq, Show)


type GivenClause cmp t = FullClause cmp t

type RuleRunner cmp t = GivenClause cmp t -> HLRMonad cmp [RuleRunnerResult]

data RuleRunnerResult = R{emptyClauseWasDerived  :: Bool,
                          givenClauseWasSubsumed :: Bool}
                deriving(Eq, Show)


withNoSidePremise :: IsOrdering cmp
                  => Rule cmp (Unary a)
                  -> RuleRunner cmp a
withNoSidePremise rule given =
    do r <- runUnaryRule rule given
       return [R{emptyClauseWasDerived  = emptyClauseWasDerivedU r,
                 givenClauseWasSubsumed = True}]


withGivenAsMain :: IsOrdering cmp
                => Rule cmp (Binary (At Nom a) (At Nom b))
                -> RuleRunner cmp (At Nom a)
withGivenAsMain rule given =
    do iu <- liftClauseSet CS.getInUse
       let ss = sidePremises rule given iu
       --
       forM ss $ \side ->
           do r <- runBinaryRule rule given side
              return undefined
              --
              when (sidePremiseWasSubsumed r) $
                  disableSubsumedPremise side
              --
              return $ R{emptyClauseWasDerived  = emptyClauseWasDerivedB r,
                         givenClauseWasSubsumed = mainPremiseWasSubsumed r}

withGivenAsSide :: IsOrdering cmp
                => Rule cmp (Binary (At Nom a) (At Nom b))
                -> RuleRunner cmp (At Nom b)
withGivenAsSide rule given =
    do iu <- liftClauseSet CS.getInUse
       let ms = mainPremises rule given iu
       --
       forM ms $ \main ->
           do r <- runBinaryRule rule main given
              --
              when (mainPremiseWasSubsumed r) $
                  disableSubsumedPremise main
              --
              return R{emptyClauseWasDerived  = emptyClauseWasDerivedB r,
                       givenClauseWasSubsumed = sidePremiseWasSubsumed r}


void :: RuleRunner cmp a
void = \_     -> return []

inOrder :: [RuleRunner cmp a] -> RuleRunner cmp a
inOrder rs    = \given -> concat `liftM` sequence [r given | r <- rs]

onlyIf :: RuleRunner cmp a -> Bool-> RuleRunner cmp a
rule `onlyIf` cond = if cond then rule else void


mkClauseHandler :: IsAdmOrdering cmp
                => Bool
                -> Bool
                -> GivenClause cmp (At Nom f)
                -> HLRMonad cmp [RuleRunnerResult]
mkClauseHandler modal hybr = \given ->
    doCase given Cases{
                    -- insert ParUnit rule here!
        atNom     = inOrder [(parNeqRule     `withGivenAsSide`),
                             (parEqRule      `withGivenAsMain`),
                             (parEqRule      `withGivenAsSide`),
                             (parPropRule    `withGivenAsSide`),
                             (parNegPropRule `withGivenAsSide`),
                             (parBoxRule     `withGivenAsSide`) `onlyIf` modal,
                             (parRelRule     `withGivenAsSide`) `onlyIf` modal],
        --
        atNegNom  = (parNeqRule `withGivenAsMain`),
        --
        atProp    = inOrder [(resPropRule `withGivenAsSide`),
                             (parPropRule `withGivenAsMain`) `onlyIf` hybr],
        --
        atNegProp = inOrder [(resPropRule    `withGivenAsMain`),
                             (parNegPropRule `withGivenAsMain`) `onlyIf` hybr],
        --
        atDiamNom = inOrder [(boxRule    `withGivenAsSide`),
                             (boxXRule   `withGivenAsSide`), -- onlyIf hasPast
                             (parRelRule `withGivenAsMain`) `onlyIf` hybr],
        --
        atDiamF   = inOrder [(resBoxRule `withGivenAsSide`),
                             (diaRule    `withNoSidePremise`)],
        --
        atBoxF    = inOrder [(boxRule    `withGivenAsMain`),
                             (boxXRule   `withGivenAsMain`), -- onlyIf hasPast
                             (parBoxRule `withGivenAsMain`)],
        --
        atConj    = (conjRule `withNoSidePremise`),
        --
        atDisj    = (disjRule `withNoSidePremise`),
        --
        atDownF   = (downRule `withNoSidePremise`),
        --
        atTop     = \_ -> return [R{emptyClauseWasDerived  = False,
                                    givenClauseWasSubsumed = True}],
        --
        atNegTop = error "Given clause contains a false formula!"
    }


disableSubsumedPremise :: IsOrdering cmp
                       => FullClause cmp (At Nom f)
                       -> HLRMonad cmp ()
disableSubsumedPremise c =  do logPremiseSubsumption c
                               Stats.recordSubsumedPremise
                               liftClauseSet . CS.removeFromInUse $ c


{- selectGiven: Given

Return "the best" clause in Clauses, given the complexity criterium.
Once every 6 cycles, it choses the oldest formula from Clauses, so
that formulas are not delayed for ever.
-}
selectGiven :: HLRMonad cmp (FullClause cmp (At Nom Opaque))
selectGiven =
    do
        count <- cycleCount
        incCycleCount
        liftClauseSet $ if (count `mod` 6 == 0)
                          then CS.oldestInClauses
                          else CS.minInClauses


{----------------------------------------------------------------------}
{- Here begins the main loop ------------------------------------------}
{----------------------------------------------------------------------}

{- solve:

   Determines the rules needed and saturates the clauses set. Returns
   True iff the set is satisfiable
-}
solve :: IsAdmOrdering cmp => HLRMonad cmp Result
solve =
    do modal <- param actModal
       hybr  <- param actHybr
       let applyRulesTo = mkClauseHandler modal hybr
       --
       fix $ \onceMore ->
         -- TODO: Tratar UnitParamodulation como un caso particular
         --       La idea es eliminar completamente todas las aparciciones
         --       del target nom y poder tirar a la mierda la clausula
         --
         do subsInfo <- liftClauseSet CS.newToClauses
            logSubsumptions subsInfo
            --
            logState
            --
            saturationFound <- liftClauseSet CS.nothingInClauses
            if saturationFound
              then return SAT    -- Input Clause Set Satisfiable
              else do
                givenClause <- selectGiven
                logGivenClause givenClause
                --
                nextId      <- liftClauseSet CS.nextClauseId
                Stats.recordGivenClause givenClause
                Stats.recordNewClauseRep nextId
                --
                rs <- applyRulesTo givenClause
                --
                case dropWhile (both (not . emptyClauseWasDerived)
                                     (not . givenClauseWasSubsumed)) rs of
                  []  -> liftClauseSet (CS.addToInUse givenClause) >> onceMore
                  r:_ -> if emptyClauseWasDerived r
                           then return UNSAT
                           else (logPremiseSubsumption givenClause >> onceMore)
