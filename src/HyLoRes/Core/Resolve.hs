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

module HyLoRes.Core.Resolve(solve, Result(..)) where

import Control.Monad(when, liftM)

import Data.List(foldl')

import Data.Array.IArray(Array, array, range, (!))

import HyLoRes.Formula(family, prefix)
import HyLoRes.Formula.Family(FormulaFamily(..), fullRange)

import HyLoRes.Clause.FullClause(FullClause, distFormula)

import HyLoRes.ClauseSet(candidatesTo)
import qualified HyLoRes.ClauseSet as CS(addToInUse, removeFromInUse,
                                         oldestInClauses, minInClauses,
                                         newToClauses, nothingInClauses,
                                         nextClauseId)

import HyLoRes.Core.Rules

import qualified HyLoRes.Statistics as Stats(recordSubsumedPremise, recordGivenClause, recordNewClauseRep)

import HyLoRes.Core.Monad
import HyLoRes.FrontEnd.PrettyPrint(logGivenClause, logState,
                                    logPremiseSubsumption, logSubsumptions)

data Result = SAT | UNSAT | TIMEOUT deriving(Eq, Show)

{---------------------------------------------------------------}
{- Generic Rules -----------------------------------------------}
{---------------------------------------------------------------}
type RuleRunner b = GivenClause -> HLRMonad RuleRunnerResult

data RuleRunnerResult = NO_MATCH     -- binary rule can be applied, but no proper clause was found
                      | EC_DERIVED   -- rule was applied, and empty clause derived
                      | APPLIED Bool -- rule was applied. True means that the given clause
                                     -- is subsumed by one of the consequents of the rule
                                     -- (so it shouldn't be moved to in-use)
                deriving(Eq, Show)


type GivenClause     = FullClause
type GivenClauseRole = PremiseType

type NonGivenClause = FullClause

ranWithGivenAs :: BinaryRule -> GivenClauseRole -> GivenClause -> HLRMonad RuleRunnerResult
ranWithGivenAs rule givenClauseRole givenClause =
    do
        auxs        <- liftClauseSet $ candidatesTo (opposite givenClauseRole) (binaryRuleId rule)  (prefix . distFormula $ givenClause)
        let runRule = case givenClauseRole of
                          Main -> runBinaryRule rule givenClause
                          Side -> flip (runBinaryRule rule) givenClause
        results <- mapM (\aux -> runRule aux >>= rulePostProccessing givenClauseRole aux) auxs
        return $! sumUpResults results

rulePostProccessing :: GivenClauseRole -> NonGivenClause -> BinaryRuleResult -> HLRMonad RuleRunnerResult
rulePostProccessing _               _        PREMISES_DID_NOT_MATCH  = return NO_MATCH
rulePostProccessing givenClauseRole nonGiven ruleResult              =
    case emptyClauseWasDerivedB ruleResult of
        True -> return EC_DERIVED
        False -> do
                     when ( wasSubsumed (opposite givenClauseRole) ruleResult ) $
                         disableSubsumedPremise nonGiven
                     return . APPLIED  $ wasSubsumed givenClauseRole ruleResult

sumUpResults :: [RuleRunnerResult] -> RuleRunnerResult
sumUpResults = foldl' pick NO_MATCH

pick :: RuleRunnerResult -> RuleRunnerResult -> RuleRunnerResult
pick  x            NO_MATCH    = x
pick  NO_MATCH     x           = x
pick  EC_DERIVED   _           = EC_DERIVED
pick  _            EC_DERIVED  = EC_DERIVED
pick (APPLIED s1) (APPLIED s2) = APPLIED (s1 || s2)

withNoSidePremise :: UnaryRule -> RuleRunner b
withNoSidePremise rule givenClause =
    do
        ruleResult <- runUnaryRule rule givenClause
        case emptyClauseWasDerivedU ruleResult of
            True  -> return EC_DERIVED
            False -> return $ APPLIED True

andThen :: forall b. (RuleRunner b) -> (RuleRunner b) -> (RuleRunner b)
andThen firstRunner secondRunner givenClause =
    do
        firstRunnerResult <- firstRunner givenClause
        case firstRunnerResult of
            NO_MATCH      -> secondRunner givenClause
            EC_DERIVED    -> return EC_DERIVED
            APPLIED True  -> return $ APPLIED True
            APPLIED False -> liftM (pick firstRunnerResult) $ secondRunner givenClause


clauseHandler :: Bool -> Array FormulaFamily (RuleRunner b)
clauseHandler actHybr = array fullRange $ map (\x -> (x, runnerFor actHybr x)) (range fullRange)

runnerFor :: Bool -> FormulaFamily -> RuleRunner b
runnerFor False AtnP       = (resPropRule      `ranWithGivenAs` Side)
runnerFor True  AtnP       = (resPropRule      `ranWithGivenAs` Side) `andThen`
                             (paramPropLitRule `ranWithGivenAs` Main)
runnerFor False AtnNotP    = (resPropRule      `ranWithGivenAs` Main)
runnerFor True  AtnNotP    = (resPropRule      `ranWithGivenAs` Main) `andThen`
                             (paramPropLitRule `ranWithGivenAs` Main)
runnerFor _     Eqnm       = (resNomRule       `ranWithGivenAs` Side) `andThen`
                             (paramNomLitRules `ranWithGivenAs` Main) `andThen`
                             (paramNomLitRules `ranWithGivenAs` Side) `andThen`
                             (paramPropLitRule `ranWithGivenAs` Side) `andThen`
                             (paramBoxRules    `ranWithGivenAs` Side) `andThen`
                             (paramRelRules    `ranWithGivenAs` Side)
runnerFor _     Neqnm      = (resNomRule       `ranWithGivenAs` Main) `andThen`
                             (paramNomLitRules `ranWithGivenAs` Main)
runnerFor False Relnm      = (boxRule          `ranWithGivenAs` Side) `andThen`
                             (boxIRule         `ranWithGivenAs` Side)
runnerFor True  Relnm      = (boxRule          `ranWithGivenAs` Side) `andThen`
                             (boxIRule         `ranWithGivenAs` Side) `andThen`
                             (paramRelRules    `ranWithGivenAs` Main)
runnerFor False RelInvnm   = (boxRule          `ranWithGivenAs` Side) `andThen`
                             (boxIRule         `ranWithGivenAs` Side)
runnerFor True  RelInvnm   = (boxRule          `ranWithGivenAs` Side) `andThen`
                             (boxIRule         `ranWithGivenAs` Side) `andThen`
                             (paramRelRules    `ranWithGivenAs` Main)
runnerFor _     AtnDiaF    = (resBoxRule       `ranWithGivenAs` Side) `andThen`
                             (withNoSidePremise diaRule)
runnerFor _     AtnDiaInvF = (resBoxInvRule    `ranWithGivenAs` Side) `andThen`
                             (withNoSidePremise diaRule)
runnerFor False AtnBoxF    = (boxRule          `ranWithGivenAs` Main) `andThen`
                             (boxIRule         `ranWithGivenAs` Main)
runnerFor True  AtnBoxF    = (boxRule          `ranWithGivenAs` Main) `andThen`
                             (boxIRule         `ranWithGivenAs` Main) `andThen`
                             (paramBoxRules    `ranWithGivenAs` Main)
runnerFor False AtnBoxInvF = (boxRule          `ranWithGivenAs` Main) `andThen`
                             (boxIRule         `ranWithGivenAs` Main) 
runnerFor True  AtnBoxInvF = (boxRule          `ranWithGivenAs` Main) `andThen`
                             (boxIRule         `ranWithGivenAs` Main) `andThen`
                             (paramBoxRules    `ranWithGivenAs` Main)
runnerFor _     AtnDownF   = (withNoSidePremise downRule)
runnerFor _     AtnDisjF   = (withNoSidePremise disjRule)
runnerFor _     AtnConjF   = (withNoSidePremise conjRule)
runnerFor _     TrivTrue   = const . return . APPLIED $ True -- The "true" clause is trivially subsumed!
runnerFor _     TrivFalse  = error "Given clause contains a false formula!"


disableSubsumedPremise :: FullClause -> HLRMonad ()
disableSubsumedPremise c =
    do
        logPremiseSubsumption c
        Stats.recordSubsumedPremise
        liftClauseSet . CS.removeFromInUse $ c


{- selectGiven: Given

Return "the best" clause in Clauses, given the complexity criterium
fixed in the LR monad. Once every 6 cycles, it choses the oldest
formula from Clauses, so that formulas are not delayed for ever.  -}

selectGiven :: HLRMonad FullClause
selectGiven =
    do
        cy <- mshowCycle
        mupdateCycle
        let choose = if (cy `mod` 6 == 0)
                        then CS.oldestInClauses
                        else CS.minInClauses
        liftClauseSet $ choose


{----------------------------------------------------------------------}
{- Here begins the main loop ------------------------------------------}
{----------------------------------------------------------------------}

{- solve:

   Determines the rules needed and saturates the clauses set. Returns
   True iff the set is satisfiable
-}
solve :: HLRMonad Result
solve = mactHybr >>= return . clauseHandler >>= solveUsing

solveUsing :: Array FormulaFamily (RuleRunner b) -> HLRMonad Result
solveUsing rules =
    do
        logState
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
                let process = rules ! (family . distFormula $ givenClause)
                processResult <-  process givenClause
                --
                case processResult of
                    EC_DERIVED            -> return UNSAT
                    --
                    APPLIED givenSubsumed -> do
                                                 if givenSubsumed
                                                   then logPremiseSubsumption givenClause
                                                   else liftClauseSet $ CS.addToInUse givenClause
                                                 --
                                                 subsInfo <- liftClauseSet CS.newToClauses
                                                 logSubsumptions subsInfo
                                                 --
                                                 solveUsing rules
                    --
                    NO_MATCH              -> do
                                                 liftClauseSet . CS.addToInUse $ givenClause
                                                 solveUsing rules
