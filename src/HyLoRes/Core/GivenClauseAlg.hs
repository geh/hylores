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

module HyLoRes.Core.GivenClauseAlg(solve) where

import Prelude hiding ( log )

import Control.Monad     ( when, liftM )
import Control.Monad.Fix ( fix )

import Data.Set ( member )

import HyLoRes.Formula ( IsOrdering, At, Nom, Opaque,
                         symbol, label )
import qualified HyLoRes.Formula as F ( doCase )

import HyLoRes.Clause             ( size )
import HyLoRes.Clause.FullClause  ( FullClause,
                                    clauseId, distFormula, occurringNoms,
                                    doCase, defaultIs, AtFormulaCases(..) )

import qualified HyLoRes.ClauseSet as CS
import HyLoRes.ClauseSet.InUse ( allClausesIdx, unitEqIdx )

import HyLoRes.Core.Rule.Base ( Rule, Binary, Unary, Subsumption(..),
                                UnaRuleResult(..), BinRuleResult(..),
                                runUnaryRule, runParUnitRule,
                                runBinaryRule, mainPremises, sidePremises )

import HyLoRes.Core.Rule.Definitions ( resPropRule, resBoxRule,
                                       boxRule,     boxXRule,
                                       parEqRule,   parNeqRule,
                                       parPropRule, parNegPropRule,
                                       parBoxRule,  parRelRule,
                                       conjRule,    disjRule,
                                       diaRule,     downRule )

import HyLoRes.AdmOrdering ( IsAdmOrdering )


import qualified HyLoRes.Statistics as Stats

import HyLo.Util    ( sequenceUntil )
import HyLoRes.Util ( atLeastOne    )

import HyLoRes.Core.Worker ( Worker, liftClauseSet,
                            cycleCount, incCycleCount,
                            param, Result (..), readFromDispatcher,
                            sendToDispatcher, sendToMain, MsgData (..),
                            sendInUseToDispatcher )

import HyLoRes.Config ( actHybr, actModal )

import HyLoRes.FrontEnd.PrettyPrint ( logGivenClause, logState,
                                      logPremiseSubsumption )

data Result cmp = SAT (HerbrandModel cmp) | UNSAT | TIMEOUT


type GivenClause cmp t = FullClause cmp t

type RuleMatcher cmp t = GivenClause cmp t -> Worker cmp [RuleApp cmp]

type RuleApp cmp = Worker cmp RuleAppResult

data RuleAppResult = R{emptyClauseWasDerived  :: Bool,
                       givenClauseSubsumption :: Subsumption}
                deriving(Eq, Show)

noNeedToContinue :: RuleAppResult -> Bool
noNeedToContinue = atLeastOne emptyClauseWasDerived givenClauseWasSubsumed
    where givenClauseWasSubsumed = (None /=) . givenClauseSubsumption

withNoSidePremise :: IsOrdering cmp
                  => Rule cmp (Unary a)
                  -> RuleMatcher cmp a
withNoSidePremise rule given = return [appUnary]
    where appUnary =
             do r <- runUnaryRule rule given
                return R{emptyClauseWasDerived  = emptyClauseWasDerivedU r,
                         givenClauseSubsumption = Semantic}

withGivenAsMain :: IsOrdering cmp
                => Rule cmp (Binary (At Nom a) (At Nom b))
                -> RuleMatcher cmp (At Nom a)
withGivenAsMain rule given =
    do iu <- liftClauseSet CS.getInUse
       let ss = sidePremises rule given iu
       --
       return . flip map ss $ \side ->
           do r <- runBinaryRule rule given side
              return undefined
              --
              when (sidePremiseSubsumption r /= None) $
                  disableSubsumedPremise (sidePremiseSubsumption r) side
              --
              return $ R{emptyClauseWasDerived  = emptyClauseWasDerivedB r,
                         givenClauseSubsumption = mainPremiseSubsumption r}

withGivenAsSide :: IsOrdering cmp
                => Rule cmp (Binary (At Nom a) (At Nom b))
                -> RuleMatcher cmp (At Nom b)
withGivenAsSide rule given =
    do iu <- liftClauseSet CS.getInUse
       let ms = mainPremises rule given iu
       --
       return . flip map ms $ \main ->
           do r <- runBinaryRule rule main given
              --
              when (mainPremiseSubsumption r /= None) $
                  disableSubsumedPremise (mainPremiseSubsumption r) main
              --
              return R{emptyClauseWasDerived  = emptyClauseWasDerivedB r,
                       givenClauseSubsumption = sidePremiseSubsumption r}

-- par-unit with given as side premise
parUnitS :: IsAdmOrdering cmp
        => RuleMatcher cmp (At Nom Nom)
parUnitS given =
    do let i  = symbol . label . distFormula $ given
       --
       all_clauses <- liftClauseSet CS.getAllFullClauses
       --
       -- Apply parUnit to every clause containing the reducing nominal.
       -- IMPORTANT: The given clause must be kept after this. There are
       -- three reasons for this:
       --  a) if the label is an skolem nom, it may be generated again!
       --  b) due to the side-conditions of the par rule, the replacing
       --     nominal might not disappear completely (it may occur in
       --     another unit-equality in clauses)
       --  c) if the formula turns out to be satisfiable, we still need
       --     this equality in order to build a proper herbrand model
       return $ [parUnitAppS c given | c <- all_clauses,
                                       i `member` occurringNoms c,
                                       --
                                       safeToApplyParUnit c given]
    --
    where parUnitAppS c d =
              do r <- runParUnitRule c d
                 --
                 disableSubsumedPremise ByParUnit c
                 --
                 return R{emptyClauseWasDerived  = emptyClauseWasDerivedB r,
                          givenClauseSubsumption = None}

-- par-unit with given as main
parUnitM :: IsAdmOrdering cmp
        => RuleMatcher cmp (At Nom f)
parUnitM given =
    do let noms_given = occurringNoms given
       --
       iu <- liftClauseSet CS.getInUse
       --
       return $ [parUnitAppM given c | c <- allClausesIdx (unitEqIdx iu),
                                       let eq = distFormula c,
                                       let i  = symbol . label $ eq,
                                       i `member` noms_given,
                                       safeToApplyParUnit given c]
    --
    where parUnitAppM c d =
              do r <- runParUnitRule c d
                 --
                 return R{emptyClauseWasDerived  = emptyClauseWasDerivedB r,
                          givenClauseSubsumption = ByParUnit}

safeToApplyParUnit :: IsOrdering cmp
                   => FullClause cmp (At Nom f)
                   -> FullClause cmp (At Nom Nom)
                   -> Bool
safeToApplyParUnit main side = F.doCase main_f (defaultIs (const True)) {
                                   atNom = \main_eq -> let
                                              i  = symbol . label $ main_f
                                              i' = symbol . label $ side_f
                                            in
                                              size main > 1 || -- (a)
                                              (i /= i')     || -- (b)
                                              main_eq > side_f
                               } -- when the main premise is a unit equality
                                 -- such that it could be also used to
                                 -- rewrite the side clause, we must
                                 -- be careful to check the main premise
                                 -- to be larger (i.e. to observe the side
                                 -- condition of the  par-@ rule).
                                 -- if this is not done, the label of the side
                                 -- might end-up vanishing from the clause set,
                                 -- compromising completeness.
                                 -- observe that if condition (b) above
                                 -- is true then, either i' matches the target
                                 -- nom of main_f and, thus, main > side,
                                 -- or else i only occurs inside a tonom
                                 -- and should be replaced too.
    --
    where main_f = distFormula main
          side_f = distFormula side

noApp :: RuleMatcher cmp a
noApp = \_     -> return []

inOrder :: [RuleMatcher cmp a] -> RuleMatcher cmp a
inOrder fs    = \given -> concat `liftM` sequence [f given | f <- fs]

onlyIf :: RuleMatcher cmp a -> Bool-> RuleMatcher cmp a
f `onlyIf` b = if b then f else noApp


cond :: (GivenClause cmp a -> Bool)
     -> RuleMatcher cmp a
     -> RuleMatcher cmp a
     -> RuleMatcher cmp a
cond p a b = \c -> if p c then a c else b c

mkRuleMatcher :: IsAdmOrdering cmp
              => Bool
              -> Bool
              -> RuleMatcher cmp (At Nom f)
mkRuleMatcher modal hybr = \given ->
    doCase given Cases{
        atNom     = cond (\c -> size c == 1) -- is it a unit equality clause?
                     parUnitS $
                     inOrder [ parUnitM,
                              (parNeqRule     `withGivenAsSide`),
                              (parEqRule      `withGivenAsMain`),
                              (parEqRule      `withGivenAsSide`),
                              (parPropRule    `withGivenAsSide`),
                              (parNegPropRule `withGivenAsSide`),
                              (parBoxRule     `withGivenAsSide`)`onlyIf` modal,
                              (parRelRule     `withGivenAsSide`)`onlyIf` modal],
        --
        atNegNom  = inOrder [ parUnitM,
                              (parNeqRule `withGivenAsMain`)],
        --
        atProp    = inOrder [ parUnitM,
                             (resPropRule `withGivenAsSide`),
                             (parPropRule `withGivenAsMain`) `onlyIf` hybr],
        --
        atNegProp = inOrder [ parUnitM,
                             (resPropRule    `withGivenAsMain`),
                             (parNegPropRule `withGivenAsMain`) `onlyIf` hybr],
        --
        atDiamNom = inOrder [ parUnitM,
                             (boxRule    `withGivenAsSide`),
                             (boxXRule   `withGivenAsSide`), -- onlyIf hasPast
                             (parRelRule `withGivenAsMain`) `onlyIf` hybr],
        --
        atDiamF   = inOrder [ parUnitM,
                             (resBoxRule `withGivenAsSide`),
                             (diaRule    `withNoSidePremise`)],
        --
        atBoxF    = inOrder [ parUnitM,
                             (boxRule    `withGivenAsMain`),
                             (boxXRule   `withGivenAsMain`), -- onlyIf hasPast
                             (parBoxRule `withGivenAsMain`)],
        --
        atConj    = inOrder [ parUnitM,
                              (conjRule `withNoSidePremise`)],
        --
        atDisj    = inOrder [ parUnitM,
                              (disjRule `withNoSidePremise`)],
        --
        atDownF   = inOrder [ parUnitM,
                              (downRule `withNoSidePremise`)],
        --
        atTop     = \_ -> return [return R{emptyClauseWasDerived  = False,
                                           givenClauseSubsumption = Semantic}],
        --
        atNegTop = error "Given clause contains a false formula!"
    }


disableSubsumedPremise :: IsOrdering cmp
                       => Subsumption
                       -> FullClause cmp (At Nom f)
                       -> Worker cmp ()
disableSubsumedPremise s c =
    do logPremiseSubsumption c s
       Stats.recordSubsumedPremise
       --
       liftClauseSet $ case s of
         IsSubset  -> CS.removeFromInUse c
         Semantic  -> CS.removeFromInUse c
         ByParUnit -> CS.removeClauseById (clauseId c)
         None      -> fail "disableSubsumedPremise: subsumption == None??"


{- selectGiven: Given

Return "the best" clause in Clauses, given the complexity criterium.
Once every 6 cycles, it choses the oldest formula from Clauses, so
that formulas are not delayed for ever.
-}
selectGiven :: Worker cmp (FullClause cmp (At Nom Opaque))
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
solve :: IsAdmOrdering cmp => [BasicClause cmp] -> HLRMonad cmp (Result cmp)
solve inputClauses=
    do modal <- param actModal
       hybr  <- param actHybr
       let rules = mkRuleMatcher modal hybr
       --
       fix $ \tryNext ->
         do block <- liftClauseSet CS.nothingInClauses
            msgData <- readFromDispatcher block
            case msgData of
                (GET_INUSE)          ->
                    do inUse <- liftClauseSet $ CS.getInUse
                       sendInUseToDispatcher inUse
                (CLAUSES newClauses) ->
                    do liftClauseSet $ CS.addAllToClauses (newClauses)
                       oldSize <- liftClauseSet CS.getClausesSize
                       log L_Comm $ concat ["Old Size : ", show oldSize]
                       --
                       let go = workerInnerLoop rules 0
                       unsat <- go
                       if unsat
                         then sendToMain UNSAT
                         else do new <- liftClauseSet CS.getNew
                                 log L_Comm $ concat ["New : ", show new]
                                 --
                                 newSize <- liftClauseSet CS.getClausesSize
                                 log L_Comm $ concat ["New Size : ", show newSize]
                                 let processed =  (oldSize - newSize)
                                 sendToDispatcher processed new
                                 log L_Comm $ concat ["Processed : ", show processed]
                                 liftClauseSet CS.emptyNew
                                 tryNext


workerInnerLoop :: IsAdmOrdering cmp
                => RuleMatcher cmp (At Nom Opaque)
                -> Int
                -> Worker cmp (Bool)
workerInnerLoop ruleAppsFor iter =
    do emptyCS <- liftClauseSet CS.nothingInClauses
       if (not emptyCS && iter < 1)
         then do logState
                 givenClause <- selectGiven
                 logGivenClause givenClause
                 Stats.recordGivenClause givenClause
                 rule_apps <- ruleAppsFor givenClause
                 --
                 rs <- sequenceUntil noNeedToContinue rule_apps
                 let last_res = last rs
                 case (null rs,
                       emptyClauseWasDerived  last_res,
                       givenClauseSubsumption last_res) of
                   --
                   (True,_,_) -> do liftClauseSet (CS.addToInUse givenClause)
                                    workerInnerLoop ruleAppsFor (iter + 1)
                   --
                   (_,True,_) -> return True
                   --
                   (_,_,None) -> do liftClauseSet (CS.addToInUse givenClause)
                                    workerInnerLoop ruleAppsFor (iter + 1)
                   --
                   (_,_,subs) -> do logPremiseSubsumption givenClause subs
                                    Stats.recordSubsumedPremise
                                    workerInnerLoop ruleAppsFor (iter + 1)
         else return False
