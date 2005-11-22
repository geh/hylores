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
    UnaryRuleResult,

    -- Rules
    resRule, boxRule, boxResRule,
    diaRule, arrRule,
    disRule, conRule,
    paramRule, paramRelRule

) where

import Data.Maybe(isJust, fromJust)

import RuleMetadata

import Formula(Formula, FormulaFamily(..), family,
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

data UnaryRuleResult = MainWasSubsumed

type BinaryRuleImplementation = MainPremise -> SidePremise -> HLRMonad BinaryRuleResult
data BinaryRule = BinaryRule{binaryRuleId  :: RuleId, 
                             runBinaryRule :: BinaryRuleImplementation}

data BinaryRuleResult = PREMISES_DID_NOT_MATCH
                      | RULE_APPLIED{mainPremiseWasSubsumed :: Bool,
                                     sidePremiseWasSubsumed :: Bool,
                                     emptyClauseWasDerived  :: Bool}

wasSubsumed :: PremiseType -> BinaryRuleResult -> Bool
wasSubsumed Main = mainPremiseWasSubsumed
wasSubsumed Side = sidePremiseWasSubsumed

onlyIf :: Bool -> HLRMonadFixed b BinaryRuleResult -> HLRMonadFixed b BinaryRuleResult
onlyIf b r = if b then r else return PREMISES_DID_NOT_MATCH


{-------- The resolution rule -----------------}
resRule :: BinaryRule
resRule = BinaryRule{binaryRuleId = RES, runBinaryRule = resRuleImpl}

resRuleImpl :: BinaryRuleImplementation
resRuleImpl mainP sideP =
    do
        let (distMain, mainP') = splitByDist . asSelClause $ mainP
        let (distSide, sideP') = splitByDist . asSelClause $ sideP
        --
        onlyIf (distMain `isComplementaryLiteralOf` distSide) $ do
            let resolvent = mainP' `union` sideP'
            liftClauseRep $ addToNew resolvent
            liftStats     $ recordFiredRule RES [resolvent]
            logConsequentForBinaryRule RES (tag mainP) (tag sideP) resolvent
            return RULE_APPLIED{mainPremiseWasSubsumed = sideP' `subsetEq` mainP',
                                sidePremiseWasSubsumed = mainP' `subsetEq` sideP',
                                emptyClauseWasDerived  = isEmpty resolvent}

                                
{---------- The BOX (elimination) rule ------------}
boxRule :: BinaryRule
boxRule = BinaryRule{binaryRuleId = BOX, runBinaryRule = boxRuleImpl}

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
            liftStats $ recordFiredRule BOX [consequent]
            logConsequentForBinaryRule BOX (tag mainP) (tag sideP) consequent
            return RULE_APPLIED{mainPremiseWasSubsumed = mainP' `contains` newFormula &&
                                                         sideP' `subsetEq` mainP', 
                                sidePremiseWasSubsumed = sideP' `contains` newFormula &&
                                                         mainP' `subsetEq` sideP',
                                emptyClauseWasDerived  = False}

{---------- Resolution over diamonds and boxes ------------}

boxResRule :: BinaryRule
boxResRule = BinaryRule{binaryRuleId = BOXRES, runBinaryRule = boxResRuleImpl}

boxResRuleImpl :: BinaryRuleImplementation
boxResRuleImpl mainP sideP =
    do
        let (distMain, mainP') = splitByDist . asSelClause $ mainP
        let (distSide, sideP') = splitByDist . asSelClause $ sideP
        onlyIf (neg distMain == distSide) $ do
            let resolvent = mainP' `union` sideP'
            liftClauseRep $ addToNew resolvent
            liftStats     $ recordFiredRule BOXRES [resolvent]
            logConsequentForBinaryRule BOXRES (tag mainP) (tag sideP) resolvent
            return RULE_APPLIED{mainPremiseWasSubsumed = sideP' `subsetEq` mainP',
                                sidePremiseWasSubsumed = mainP' `subsetEq` sideP',
                                emptyClauseWasDerived  = isEmpty resolvent}


{------------- The rule for splitting diamonds -----------}
diaRule :: UnaryRule
diaRule = UnaryRule{unaryRuleId = DIA, runUnaryRule = diaRuleImpl}

diaRuleImpl :: UnaryRuleImplementation
diaRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist . asSelClause $ mainP
        let newNom         = toNom dist
        let (f1, f2)       = splitDia dist newNom
        let consequents    = [add f1 mainP', add f2 mainP']
        liftClauseRep $ addAllToNew consequents
        liftStats     $ recordFiredRule DIA consequents
        logConsequentsForUnaryRule DIA (tag mainP) consequents
        return MainWasSubsumed

{------------- The rule for removing downarrows -----------}
arrRule :: UnaryRule
arrRule = UnaryRule{unaryRuleId = ARR, runUnaryRule = arrRuleImpl}

arrRuleImpl :: UnaryRuleImplementation
arrRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist . asSelClause $ mainP
        let newFormula     = arrConsequent dist
        let consequent     = add newFormula mainP'
        liftClauseRep $ addToNew consequent
        liftStats     $ recordFiredRule ARR [consequent]
        logConsequentForUnaryRule ARR (tag mainP) consequent
        return MainWasSubsumed


{------------- The rule for disjunctions ------------}
disRule :: UnaryRule
disRule = UnaryRule{unaryRuleId = DIS, runUnaryRule = disRuleImpl}

disRuleImpl :: UnaryRuleImplementation
disRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist . asSelClause $ mainP
        let consequent     = foldr add mainP' (listAtDis dist)
        liftClauseRep $ addToNew consequent
        liftStats     $ recordFiredRule DIS [consequent]
        logConsequentForUnaryRule DIS (tag mainP) consequent              
        return MainWasSubsumed


{------------- The rule for disjunctions ------------}
conRule :: UnaryRule
conRule = UnaryRule{unaryRuleId = CON, runUnaryRule = conRuleImpl}

conRuleImpl :: UnaryRuleImplementation
conRuleImpl mainP =
    do
        let (dist, mainP') = splitByDist . asSelClause $ mainP
        let consequents    = map (flip add mainP') (listAtCon dist)
        liftClauseRep $ addAllToNew consequents
        liftStats     $ recordFiredRule CON consequents
        logConsequentsForUnaryRule CON (tag mainP) consequents
        return MainWasSubsumed

{------------ The rule for "label" paramodulation (i.e. paramodulation restricted to labels) -------}
paramRule :: BinaryRule
paramRule = BinaryRule{binaryRuleId = PARAM, runBinaryRule = paramRuleImpl}

paramRuleImpl :: BinaryRuleImplementation
paramRuleImpl mainP sideP =
    do
        let (distMain, mainP') = splitByDist . asSelClause $ mainP
        let (distSide, sideP') = splitByDist . asSelClause $ sideP
        --
        onlyIf (prefix distMain == prefix distSide && 
                (family distMain /= Eqnm || -- cheaper way of comparing the size of the formulas
                 admOrdCmp (removePrefix distMain) (removePrefix distSide) == GT)) $ do
            let newFormula = replaceNom (prefix distMain) (targetNom distMain) distSide
            let consequent = add newFormula (mainP' `union` sideP')
            --
            liftClauseRep $ addToNew consequent
            liftStats $ recordFiredRule PARAM [consequent]
            logConsequentForBinaryRule PARAM (tag mainP) (tag sideP) consequent
            --
            return RULE_APPLIED{mainPremiseWasSubsumed = mainP' `contains` newFormula &&
                                                         sideP' `subsetEq` mainP',
                                sidePremiseWasSubsumed = sideP' `contains` newFormula &&
                                                         mainP' `subsetEq` sideP',
                                emptyClauseWasDerived  = False}


{------------ The rule for paramodulation of relations -------}
{-  (decides the rule to use according to the main premise)  -}
paramRelRule :: BinaryRule
paramRelRule = BinaryRule{binaryRuleId = PARAMREL, runBinaryRule = paramRelRuleImpl}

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
                liftStats $ recordFiredRule PARAMREL consequents
                logConsequentsForBinaryRule PARAMREL (tag mainP) (tag sideP) consequents
                --
                return RULE_APPLIED{mainPremiseWasSubsumed = (mainP' `contains` f1 ||
                                                              mainP' `contains` f2) &&
                                                              sideP' `subsetEq` mainP',
                                    sidePremiseWasSubsumed = (sideP' `contains` f1 ||
                                                              sideP' `contains` f2) &&
                                                              mainP' `subsetEq` sideP',
                                    emptyClauseWasDerived  = False}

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