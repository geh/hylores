----------------------------------------------------
--                                                --
-- Rules.hs:                                      --
-- The implementation of all the rules of the     --
-- calculus       .                               --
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

module Rules(

    -- Rule type
    UnaryRule(..), BinaryRule(..),

    -- Re-exported
    RuleId(..), PremiseType(..), opposite,

    -- Rule results
    BinaryRuleResult(..), wasSubsumed,
    UnaryRuleResult(..),

    -- Rules
    resPropRule, resNomRule, resBoxRule,
    boxRule, diaRule, downRule,
    disjRule, conjRule,
    paramRule, paramRelRule

) where

import Data.Maybe(isJust, fromJust)

import RuleMetadata

import Formula(Formula, FormulaFamily(..), familyIs,
               at, neg, diamond, nom, relation,
               invToNom, toNom, isInputNom,
               admOrdCmp,
               prefix, removePrefix,
               targetNom, replaceNom,
               isComplementaryLiteralOf,
               boxConsequent, arrConsequent,
               splitDia,
               listAtDis, listAtCon)

import SimpleClause(union, add, isEmpty, subsetEq, contains)
import SelClause(splitByDist)

import ClauseRepository(TaggedClause, tag, asSelClause, addToNew, addAllToNew)

import Statistics(recordFiredRule)
import PrettyPrint(logConsequentForBinaryRule, logConsequentsForBinaryRule,
                   logConsequentForUnaryRule, logConsequentsForUnaryRule)

import LR


type MainPremise = TaggedClause
type SidePremise = TaggedClause

type UnaryRuleImplementation = MainPremise -> HLRMonad UnaryRuleResult
data UnaryRule  = UnaryRule{unaryRuleId :: RuleId, runUnaryRule :: UnaryRuleImplementation}

data UnaryRuleResult = U_RULE_APPLIED{emptyClauseWasDerivedU :: Bool}

type BinaryRuleImplementation = MainPremise -> SidePremise -> HLRMonad BinaryRuleResult
data BinaryRule = BinaryRule{binaryRuleId  :: RuleId,
                             runBinaryRule :: BinaryRuleImplementation}

data BinaryRuleResult = PREMISES_DID_NOT_MATCH
                      | B_RULE_APPLIED{mainPremiseWasSubsumed :: Bool,
                                       sidePremiseWasSubsumed :: Bool,
                                       emptyClauseWasDerivedB :: Bool}

wasSubsumed :: PremiseType -> BinaryRuleResult -> Bool
wasSubsumed Main = mainPremiseWasSubsumed
wasSubsumed Side = sidePremiseWasSubsumed

onlyIf :: Bool -> HLRMonadFixed b BinaryRuleResult -> HLRMonadFixed b BinaryRuleResult
onlyIf b r = if b then r else return PREMISES_DID_NOT_MATCH


{-------- The resolution rule -----------------}
resPropRule, resNomRule :: BinaryRule
resPropRule = BinaryRule{binaryRuleId = R_ResP, runBinaryRule = resRuleImpl R_ResP}
resNomRule  = BinaryRule{binaryRuleId = R_ResN, runBinaryRule = resRuleImpl R_ResN}

resRuleImpl :: RuleId -> BinaryRuleImplementation
resRuleImpl ruleId mainP sideP =
    do
        let (distMain, mainP') = splitByDist . asSelClause $ mainP
        let (distSide, sideP') = splitByDist . asSelClause $ sideP
        --
        onlyIf (distMain `isComplementaryLiteralOf` distSide) $ do
            let resolvent = mainP' `union` sideP'
            liftClauseRep $ addToNew resolvent
            liftStats     $ recordFiredRule ruleId [resolvent]
            logConsequentForBinaryRule ruleId (tag mainP) (tag sideP) resolvent
            return B_RULE_APPLIED{mainPremiseWasSubsumed = sideP' `subsetEq` mainP',
                                  sidePremiseWasSubsumed = mainP' `subsetEq` sideP',
                                  emptyClauseWasDerivedB = isEmpty resolvent}


{---------- The BOX (elimination) rule ------------}
boxRule :: BinaryRule
boxRule = BinaryRule{binaryRuleId = R_Box, runBinaryRule = boxRuleImpl}

boxRuleImpl :: BinaryRuleImplementation
boxRuleImpl mainP sideP =
    do
        let (distMain, mainP') = splitByDist . asSelClause $ mainP
        let (distSide, sideP') = splitByDist . asSelClause $ sideP
        let maybeNewFormula    = boxConsequent distMain distSide
        onlyIf (isJust maybeNewFormula) $ do
            let newFormula = fromJust maybeNewFormula
            let consequent = add newFormula (mainP' `union` sideP')
            liftClauseRep $ addToNew consequent
            liftStats $ recordFiredRule R_Box [consequent]
            logConsequentForBinaryRule R_Box (tag mainP) (tag sideP) consequent
            return B_RULE_APPLIED{mainPremiseWasSubsumed = mainP' `contains` newFormula &&
                                                           sideP' `subsetEq` mainP',
                                  sidePremiseWasSubsumed = sideP' `contains` newFormula &&
                                                           mainP' `subsetEq` sideP',
                                  emptyClauseWasDerivedB = False}

{---------- Resolution over diamonds and boxes ------------}

resBoxRule :: BinaryRule
resBoxRule = BinaryRule{binaryRuleId = R_ResB, runBinaryRule = resBoxRuleImpl}

resBoxRuleImpl :: BinaryRuleImplementation
resBoxRuleImpl mainP sideP =
    do
        let (distMain, mainP') = splitByDist . asSelClause $ mainP
        let (distSide, sideP') = splitByDist . asSelClause $ sideP
        onlyIf (neg distMain == distSide) $ do
            let resolvent = mainP' `union` sideP'
            liftClauseRep $ addToNew resolvent
            liftStats     $ recordFiredRule R_ResB [resolvent]
            logConsequentForBinaryRule R_ResB (tag mainP) (tag sideP) resolvent
            return B_RULE_APPLIED{mainPremiseWasSubsumed = sideP' `subsetEq` mainP',
                                  sidePremiseWasSubsumed = mainP' `subsetEq` sideP',
                                  emptyClauseWasDerivedB = isEmpty resolvent}


{------------- The rule for splitting diamonds -----------}
diaRule :: UnaryRule
diaRule = UnaryRule{unaryRuleId = R_Dia, runUnaryRule = diaRuleImpl}

diaRuleImpl :: UnaryRuleImplementation
diaRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist . asSelClause $ mainP
        let newNom         = toNom dist
        let (relij, atjF)  = splitDia dist newNom
        let consequents    = [add relij mainP', add atjF mainP']
        liftClauseRep $ addAllToNew consequents
        liftStats     $ recordFiredRule R_Dia consequents
        logConsequentsForUnaryRule R_Dia (tag mainP) consequents
        return U_RULE_APPLIED{emptyClauseWasDerivedU = isEmpty mainP' &&
                                                       familyIs TrivFalse atjF}

{------------- The rule for removing downarrows -----------}
downRule :: UnaryRule
downRule = UnaryRule{unaryRuleId = R_Down, runUnaryRule = downRuleImpl}

downRuleImpl :: UnaryRuleImplementation
downRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist . asSelClause $ mainP
        let newFormula     = arrConsequent dist
        let consequent     = add newFormula mainP'
        liftClauseRep $ addToNew consequent
        liftStats     $ recordFiredRule R_Down [consequent]
        logConsequentForUnaryRule R_Down (tag mainP) consequent
        return U_RULE_APPLIED{emptyClauseWasDerivedU = isEmpty consequent}


{------------- The rule for disjunctions ------------}
disjRule :: UnaryRule
disjRule = UnaryRule{unaryRuleId = R_Disj, runUnaryRule = disjRuleImpl}

disjRuleImpl :: UnaryRuleImplementation
disjRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist . asSelClause $ mainP
        let consequent     = foldr add mainP' (listAtDis dist)
        liftClauseRep $ addToNew consequent
        liftStats     $ recordFiredRule R_Disj [consequent]
        logConsequentForUnaryRule R_Disj (tag mainP) consequent
        return U_RULE_APPLIED{emptyClauseWasDerivedU = isEmpty consequent}


{------------- The rule for disjunctions ------------}
conjRule :: UnaryRule
conjRule = UnaryRule{unaryRuleId = R_Conj, runUnaryRule = conjRuleImpl}

conjRuleImpl :: UnaryRuleImplementation
conjRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist . asSelClause $ mainP
        let consequents    = map (flip add mainP') (listAtCon dist)
        liftClauseRep $ addAllToNew consequents
        liftStats     $ recordFiredRule R_Conj consequents
        logConsequentsForUnaryRule R_Conj (tag mainP) consequents
        return U_RULE_APPLIED{emptyClauseWasDerivedU = isEmpty mainP' &&
                                                       any isEmpty consequents}

{------------ The rule for "label" paramodulation (i.e. paramodulation restricted to labels) -------}
paramRule :: BinaryRule
paramRule = BinaryRule{binaryRuleId = R_Par, runBinaryRule = paramRuleImpl}

paramRuleImpl :: BinaryRuleImplementation
paramRuleImpl mainP sideP =
    do
        let (distMain, mainP') = splitByDist . asSelClause $ mainP
        let (distSide, sideP') = splitByDist . asSelClause $ sideP
        let distMainIsEq       = familyIs Eqnm distMain
        --
        onlyIf (prefix distMain == prefix distSide &&
                (not distMainIsEq ||    -- cheaper way of comparing the size of the formulas
                 admOrdCmp (removePrefix distMain) (removePrefix distSide) == GT)) $ do
            let newFormula = replaceNom (prefix distSide) (targetNom distSide) distMain
            let consequent = add newFormula (mainP' `union` sideP')
            --
            liftClauseRep $ addToNew consequent
            liftStats $ recordFiredRule R_Par [consequent]
            logConsequentForBinaryRule R_Par (tag mainP) (tag sideP) consequent
            --
            return B_RULE_APPLIED{mainPremiseWasSubsumed = sideP' `subsetEq` mainP',
                                  sidePremiseWasSubsumed = distMainIsEq &&
                                                           sideP' `contains` newFormula &&
                                                           mainP' `subsetEq` sideP',
                                  emptyClauseWasDerivedB = False}


{------------ The rule for paramodulation of relations -------}
{-  (decides the rule to use according to the main premise)  -}
paramRelRule :: BinaryRule
paramRelRule = BinaryRule{binaryRuleId = R_ParRel, runBinaryRule = paramRelRuleImpl}

paramRelRuleImpl :: BinaryRuleImplementation
paramRelRuleImpl mainP sideP =
    do
        let (distMain, mainP') = splitByDist . asSelClause $ mainP
        let (distSide, sideP') = splitByDist . asSelClause $ sideP
        --
        onlyIf (prefix distMain == prefix distSide) $
            if (isInputNom . targetNom $ distMain)
            then
                paramRuleImpl mainP sideP
            else do
                let (f1, f2)    = doParamRel distMain distSide
                let theRest     = (mainP' `union` sideP')
                let consequents = [add f1 theRest, add f2 theRest]
                --
                liftClauseRep $ addAllToNew consequents
                liftStats $ recordFiredRule R_ParRel consequents
                logConsequentsForBinaryRule R_ParRel (tag mainP) (tag sideP) consequents
                --
                return B_RULE_APPLIED{mainPremiseWasSubsumed =  sideP' `subsetEq` mainP',
                                      sidePremiseWasSubsumed = (sideP' `contains` f1 ||
                                                                sideP' `contains` f2) &&
                                                                mainP' `subsetEq` sideP',
                                      emptyClauseWasDerivedB = False}

{- paramRelFormula: Given

  - a formula of the form @_s t (an equality}
  - a formula of the form @_s<>n (a relation) such that n is
    not an input nominal

  returns the two formulas generated by the PARAM-REL rule

-}
doParamRel :: Formula -> Formula -> (Formula,Formula)
doParamRel rel eq = (at t (diamond r k), at n k)
    where t  = targetNom eq
          n  = targetNom rel
          r  = (relation . removePrefix) rel
          k  = nom k'
          k' = toNom (at t ((removePrefix.invToNom) n))