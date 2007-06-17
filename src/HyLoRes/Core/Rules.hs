----------------------------------------------------
--                                                --
-- HyLoRes.Core.Rules:                            --
-- The implementation of all the rules of the     --
-- calculus       .                               --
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

module HyLoRes.Core.Rules(

    -- Rule type
    UnaryRule(..), BinaryRule(..),

    -- Re-exported
    RuleId(..), PremiseType(..), opposite,

    -- Rule results
    BinaryRuleResult(..), wasSubsumed,
    UnaryRuleResult(..),

    -- Rules
    resPropRule, resNomRule, resBoxRule, resBoxInvRule,
    boxRule, diaRule, downRule, boxIRule,
    disjRule, conjRule,
    paramPropLitRule, paramNomLitRules,
    paramBoxRules, paramRelRules

) where

import Control.Monad(guard)
import Data.List(foldl')
import Data.Maybe(isJust, fromJust, maybeToList, fromMaybe)

import HyLoRes.Core.RuleMetadata

import HyLoRes.Formula(Formula, FormulaFamily(..), familyIs,
                       at, neg, nom, modality,
                       invToNom, toNom, isInputNom,
                       admOrdCmp,
                       prefix, removePrefix, targetNom,
                       hasNom, replaceNom,
                       isComplementaryLiteralOf,
                       boxConsequent, arrConsequent,
                       splitDia,
                       listAtDis, listAtCon)

import HyLoRes.Clause(Clause(isEmpty, subsetEq, contains))
import HyLoRes.Clause.BasicClause(union, add)
import HyLoRes.Clause.FullClause(FullClause, clauseId, splitByDist)

import HyLoRes.ClauseSet(addToNew, addAllToNew)

import qualified HyLoRes.Statistics as Stats(recordFiredRule)
import HyLoRes.FrontEnd.PrettyPrint(logConsequentForBinaryRule, logConsequentsForBinaryRule,
                                    logConsequentForUnaryRule, logConsequentsForUnaryRule)

import HyLoRes.Core.Monad


type MainPremise = FullClause
type SidePremise = FullClause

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

onlyIf :: Bool -> HLRMonad BinaryRuleResult -> HLRMonad BinaryRuleResult
onlyIf b r = if b then r else return PREMISES_DID_NOT_MATCH


{-------- The resolution rule -----------------}
resPropRule, resNomRule :: BinaryRule
resPropRule = BinaryRule{binaryRuleId = R_ResP, runBinaryRule = resRuleImpl R_ResP}
resNomRule  = BinaryRule{binaryRuleId = R_ResN, runBinaryRule = resRuleImpl R_ResN}

resRuleImpl :: RuleId -> BinaryRuleImplementation
resRuleImpl ruleId mainP sideP =
    do
        let (distMain, mainP') = splitByDist mainP
        let (distSide, sideP') = splitByDist sideP
        --
        onlyIf (distMain `isComplementaryLiteralOf` distSide) $ do
            let resolvent = mainP' `union` sideP'
            liftClauseSet $ addToNew resolvent
            Stats.recordFiredRule ruleId [resolvent]
            logConsequentForBinaryRule ruleId (clauseId mainP) (clauseId sideP) resolvent
            return B_RULE_APPLIED{mainPremiseWasSubsumed = sideP' `subsetEq` mainP',
                                  sidePremiseWasSubsumed = mainP' `subsetEq` sideP',
                                  emptyClauseWasDerivedB = isEmpty resolvent}


{---------- The BOX (elimination) rule ------------}
boxRule :: BinaryRule
boxRule = BinaryRule{binaryRuleId = R_Box, runBinaryRule = boxRuleImpl}

boxIRule :: BinaryRule
boxIRule = BinaryRule{binaryRuleId = R_BoxI, runBinaryRule = boxRuleImpl}

boxRuleImpl :: BinaryRuleImplementation
boxRuleImpl mainP sideP =
    do
        let (distMain, mainP') = splitByDist mainP
        let (distSide, sideP') = splitByDist sideP
        let maybeNewFormula    = boxConsequent distMain distSide
        onlyIf (isJust maybeNewFormula) $ do
            let newFormula = fromJust maybeNewFormula
            let consequent = add newFormula (mainP' `union` sideP')
            liftClauseSet $ addToNew consequent
            Stats.recordFiredRule R_Box [consequent]
            logConsequentForBinaryRule R_Box (clauseId mainP) (clauseId sideP) consequent
            return B_RULE_APPLIED{mainPremiseWasSubsumed = mainP' `contains` newFormula &&
                                                           sideP' `subsetEq` mainP',
                                  sidePremiseWasSubsumed = sideP' `contains` newFormula &&
                                                           mainP' `subsetEq` sideP',
                                  emptyClauseWasDerivedB = isEmpty mainP' && isEmpty sideP' &&
                                                           familyIs TrivFalse newFormula}

{---------- Resolution over diamonds and boxes ------------}

resBoxRule, resBoxInvRule :: BinaryRule
resBoxRule    = BinaryRule{binaryRuleId = R_ResB, runBinaryRule = resBoxRuleImpl}
resBoxInvRule = BinaryRule{binaryRuleId = R_ResBI, runBinaryRule = resBoxRuleImpl}

resBoxRuleImpl :: BinaryRuleImplementation
resBoxRuleImpl mainP sideP =
    do
        let (distMain, mainP') = splitByDist mainP
        let (distSide, sideP') = splitByDist sideP
        onlyIf (neg distMain == distSide) $ do
            let resolvent = mainP' `union` sideP'
            liftClauseSet $ addToNew resolvent
            Stats.recordFiredRule R_ResB [resolvent]
            logConsequentForBinaryRule R_ResB (clauseId mainP) (clauseId sideP) resolvent
            return B_RULE_APPLIED{mainPremiseWasSubsumed = sideP' `subsetEq` mainP',
                                  sidePremiseWasSubsumed = mainP' `subsetEq` sideP',
                                  emptyClauseWasDerivedB = isEmpty resolvent}


{------------- The rule for splitting diamonds -----------}
diaRule :: UnaryRule
diaRule = UnaryRule{unaryRuleId = R_Dia, runUnaryRule = diaRuleImpl}

diaRuleImpl :: UnaryRuleImplementation
diaRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist mainP
        let newNom         = toNom dist
        let (relij, atjF)  = splitDia dist newNom
        let consequents    = [add relij mainP', add atjF mainP']
        liftClauseSet $ addAllToNew consequents
        Stats.recordFiredRule R_Dia consequents
        logConsequentsForUnaryRule R_Dia (clauseId mainP) consequents
        return U_RULE_APPLIED{emptyClauseWasDerivedU = isEmpty mainP' &&
                                                       familyIs TrivFalse atjF}

{------------- The rule for removing downarrows -----------}
downRule :: UnaryRule
downRule = UnaryRule{unaryRuleId = R_Down, runUnaryRule = downRuleImpl}

downRuleImpl :: UnaryRuleImplementation
downRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist mainP
        let newFormula     = arrConsequent dist
        let consequent     = add newFormula mainP'
        liftClauseSet $ addToNew consequent
        Stats.recordFiredRule R_Down [consequent]
        logConsequentForUnaryRule R_Down (clauseId mainP) consequent
        return U_RULE_APPLIED{emptyClauseWasDerivedU = isEmpty consequent}


{------------- The rule for disjunctions ------------}
disjRule :: UnaryRule
disjRule = UnaryRule{unaryRuleId = R_Disj, runUnaryRule = disjRuleImpl}

disjRuleImpl :: UnaryRuleImplementation
disjRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist mainP
        let consequent     = foldl' (flip add) mainP' (listAtDis dist)
        liftClauseSet $ addToNew consequent
        Stats.recordFiredRule R_Disj [consequent]
        logConsequentForUnaryRule R_Disj (clauseId mainP) consequent
        return U_RULE_APPLIED{emptyClauseWasDerivedU = isEmpty consequent}


{------------- The rule for conjunctions ------------}
conjRule :: UnaryRule
conjRule = UnaryRule{unaryRuleId = R_Conj, runUnaryRule = conjRuleImpl}

conjRuleImpl :: UnaryRuleImplementation
conjRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist mainP
        let consequents    = map (flip add mainP') (listAtCon dist)
        liftClauseSet $ addAllToNew consequents
        Stats.recordFiredRule R_Conj consequents
        logConsequentsForUnaryRule R_Conj (clauseId mainP) consequents
        return U_RULE_APPLIED{emptyClauseWasDerivedU = isEmpty mainP' &&
                                                       any isEmpty consequents}

{-=============== Paramodulation rules begin here ==============-}

type Paramodulator = Formula -> Formula -> Maybe Formula

doFullParam :: Paramodulator
doFullParam distMain distSide =
    do
        let prefixSide = prefix distSide
        guard (hasNom prefixSide distMain)
        return $ replaceNom prefixSide (targetNom distSide) distMain

paramRuleSubsAndNonSubsImpl :: (RuleId, Paramodulator) -> (RuleId, Paramodulator) -> BinaryRuleImplementation
paramRuleSubsAndNonSubsImpl subsParam nonSubsParam mainP sideP =
    do
        let (distMain, mainP') = splitByDist mainP
        let (distSide, sideP') = splitByDist sideP
        let mainIsSubsumed     = sideP' `subsetEq` mainP'
        let (paramId, doParam) = if mainIsSubsumed then subsParam else nonSubsParam
        paramodulatedFormula <- return $ doParam distMain distSide
        onlyIf (isJust paramodulatedFormula) $ do
            let newFormula = fromJust paramodulatedFormula
            let consequent = add newFormula (mainP' `union` sideP')
            --
            liftClauseSet . addToNew $ consequent
            Stats.recordFiredRule paramId [consequent]
            logConsequentForBinaryRule paramId (clauseId mainP) (clauseId sideP) consequent
            --
            return B_RULE_APPLIED{mainPremiseWasSubsumed = mainIsSubsumed,
                                    sidePremiseWasSubsumed = familyIs Eqnm distMain &&
                                                            sideP' `contains` newFormula &&
                                                            mainP' `subsetEq` sideP',
                                    emptyClauseWasDerivedB = False}

{----------- Ordered paramodulation on the labels of propositions -------------}
paramPropLitRule :: BinaryRule
paramPropLitRule = BinaryRule{binaryRuleId = R_ParP,
                           runBinaryRule = paramPropRuleImpl}

paramPropRuleImpl :: BinaryRuleImplementation
paramPropRuleImpl mainP sideP =
    do
        let (distMain, mainP') = splitByDist mainP
        let (distSide, sideP') = splitByDist sideP
        --
        onlyIf (prefix distMain == prefix distSide) $ do
            let newFormula = at (targetNom distSide) (removePrefix distMain)
            let consequent = add newFormula (mainP' `union` sideP')
            --
            liftClauseSet . addToNew $ consequent
            Stats.recordFiredRule R_ParP [consequent]
            logConsequentForBinaryRule R_ParP (clauseId mainP) (clauseId sideP) consequent
            --
            return B_RULE_APPLIED{mainPremiseWasSubsumed = sideP' `subsetEq` mainP',
                                  sidePremiseWasSubsumed = False,
                                  emptyClauseWasDerivedB = False}


{------------ Ordered paramodulation on the labels of equalities or ------------}
{------------   full paramodulation when main premise is subsumed   ------------}
paramNomLitRules :: BinaryRule
paramNomLitRules = BinaryRule{binaryRuleId = R_ParN,
                              runBinaryRule = paramRuleSubsAndNonSubsImpl (R_ParSubsN, doParSubsN) (R_ParN, doParN)}

doParN :: Paramodulator
doParN distMain distSide =
    do
        let prefixMain   = prefix distMain
        let prefixSide   = prefix distSide
        let unprefixMain = removePrefix distMain
        let unprefixSide = removePrefix distSide
        guard (prefixMain == prefixSide &&  admOrdCmp unprefixMain unprefixSide == GT)
        return $ at (targetNom distSide) unprefixMain

doParSubsN :: Paramodulator
doParSubsN distMain distSide =
    do
        guard (admOrdCmp (removePrefix distMain) (removePrefix distSide) == GT)
        doFullParam distMain distSide

{------------ Ordered paramodulation on the labels of boxes or    ------------}
{------------   full paramodulation when main premise is subsumed ------------}
paramBoxRules :: BinaryRule
paramBoxRules = BinaryRule{binaryRuleId = R_ParB,
                          runBinaryRule = paramRuleSubsAndNonSubsImpl (R_ParSubsB, doFullParam) (R_ParB, doParB)}

doParB :: Paramodulator
doParB distMain distSide =
    do
        let prefixSide = prefix distSide
        guard (prefixSide == prefix distMain)
        return $ replaceNom prefixSide (targetNom distSide) distMain


{-------- Special ordered paramodulation on the labels of relations ------}
{--------      (extended when the main premise is subsumed)         ------}
paramRelRules :: BinaryRule
paramRelRules = BinaryRule{binaryRuleId = R_ParR,
                           runBinaryRule = paramRelRulesImpl}

paramRelRulesImpl :: BinaryRuleImplementation
paramRelRulesImpl mainP sideP =
    do
        (_, mainP') <- return . splitByDist $ mainP
        (_, sideP') <- return . splitByDist $ sideP
        --
        if sideP' `subsetEq` mainP'
            then
                paramRelRuleTwoConsequentsImpl True (R_ParSubsR, doParamSubsRel) mainP sideP
            else
                paramRelRuleTwoConsequentsImpl False (R_ParR, doParamRel) mainP sideP


paramRelRuleTwoConsequentsImpl :: Bool -> (RuleId, RelParamodulator) -> BinaryRuleImplementation
paramRelRuleTwoConsequentsImpl mainIsSubsumed (ruleId, doParam) mainP sideP =
    do
        (distMain, mainP')  <- return . splitByDist $ mainP
        (distSide, sideP')  <- return . splitByDist $ sideP
        let paramodFormulas = doParam distMain distSide
        --
        onlyIf (isJust paramodFormulas) $ do
            (f1, f2) <- return . fromJust $ paramodFormulas
            let theRest     = (mainP' `union` sideP')
            let consequents = add f1 theRest : (maybeToList $ fmap (flip add theRest) f2)
            --
            liftClauseSet $ addAllToNew consequents
            Stats.recordFiredRule ruleId consequents
            logConsequentsForBinaryRule ruleId (clauseId mainP) (clauseId sideP) consequents
            --
            return B_RULE_APPLIED{mainPremiseWasSubsumed =  mainIsSubsumed,
                                  sidePremiseWasSubsumed = (sideP' `contains` f1 ||
                                                            (fromMaybe False $ fmap (contains sideP') f2)) &&
                                                            mainP' `subsetEq` sideP',
                                  emptyClauseWasDerivedB = False}

type RelParamodulator = Formula -> Formula -> Maybe (Formula, Maybe Formula)

doParamRel :: RelParamodulator
doParamRel rel eq =
    do
        let prefixEq  = prefix eq
        let targetEq  = targetNom eq
        let targetRel = targetNom rel
        guard (prefix rel == prefixEq)
        if isInputNom targetRel
            then
                return (replaceNom prefixEq targetEq rel, Nothing)
            else
                do
                    let k  = nom . toNom $ at targetEq (removePrefix . invToNom $ targetRel)
                    return (at targetEq $ (modality .removePrefix $ rel) k, Just $ at targetRel k)

doParamSubsRel :: RelParamodulator
doParamSubsRel rel eq
    | prefixEq == prefix rel        = doParamRel rel eq
    | prefixEq == targetNom rel &&
      isInputNom targetEq           = return (replaceNom prefixEq targetEq rel, Nothing)
    | otherwise                     = Nothing
    where prefixEq = prefix eq
          targetEq = targetNom eq
