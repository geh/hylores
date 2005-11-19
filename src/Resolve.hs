----------------------------------------------------
--                                                --
-- Resolve.hs:                                    --
-- Resolution loop, including the implementation  --
-- of all the rules.                              --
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

module Resolve(solve, Result(..)) where

import Control.Monad.State

import Base(both,partition)
import Formula

import SimpleClause(union, add, isEmpty, subsetEq)
import SelClause(distFormula, deleteDist)
import FastClause(toSimpleClause)

import ClauseRepository(TaggedClause, tag, asSelClause)
import qualified ClauseRepository as CR hiding (TaggedClause, showSave, tag, asSelClause)

import Statistics

import LR
import PrettyPrint

data Result = SAT | UNSAT | TIMEOUT deriving(Eq, Show)

{---------------------------------------------------------------}
{- Generic Rules -----------------------------------------------}
{---------------------------------------------------------------}
type Rule = TaggedClause -> HLRMonad RuleResult
type RuleList b = [TaggedClause -> HLRMonadFixed b RuleResult]

data RuleResult = WRONG_RULE   -- can't apply this rule
                      | NO_MATCH     -- rule can be applied, but no matching rule was found
                      | EC_DERIVED   -- rule was applied, and empty clause derived
                      | APPLIED Bool -- rule was applied. True means that the given clause
                                     -- is subsumed by one of the consequents of the rule
                                     -- (so it shouldn't be moved to in-use)
                deriving(Eq, Show)



{------------------------------------------------------------------------}
{- Here begins resolution treatment--------------------------------------}
{------------------------------------------------------------------------}
{- mdoRes: Given

   - a (given) clause cl, that can be either a main or auxiliary premise
     of the RES rule
   - a list of in-use clauses that can play the opposite role of cl
     in the RES rule

   applies the RES rule between cl and all the matching candidate
   clauses. Returns NO_MATCH if no clause in the list of in-use
   clauses can be used to as premise of the rule. Otherwise, it
   returns APPLIED b
-}
mdoRes :: TaggedClause -> [TaggedClause] -> HLRMonad RuleResult
mdoRes tc candidates =
    let {
        cl               = asSelClause tc;
        distF            = distFormula cl;
        matchingClauses  = filter isComp candidates;
        matchingClauses' = map  taggedSubclause matchingClauses;
        taggedSubclause  = \c -> (tag c, toSimpleClause . deleteDist . asSelClause $ c);
        cl'              = toSimpleClause (deleteDist cl);
        isComp           = (distF `isComplementaryLiteralOf`) . distFormula. asSelClause;
        resolvents       = map snd taggedResolvents;
        taggedResolvents = map resolve matchingClauses';
        resolve (id, d)  = (id, cl' `union` d);
        givenSubsumed    = any ((flip subsetEq cl').snd) matchingClauses';
        inUseSubsumed    = filter inUseSubsTest matchingClauses;
        inUseSubsTest    = (subsetEq cl') . toSimpleClause . deleteDist . asSelClause;
    } in do {
        if (null matchingClauses)
            then return NO_MATCH
            else if ( any isEmpty resolvents )
                then do {
                    liftStats $ recordFiredRule RES resolvents;
                    return EC_DERIVED;
                }
                else do {
                    mprintRes taggedResolvents;
                    liftStats $ recordFiredRule RES resolvents;
                    mdisableSubsumedPremises inUseSubsumed;
                    liftClauseRep $ CR.addAllToNew resolvents;
                    return (APPLIED givenSubsumed);
                }
    }



{- mtestRes: Given

  - a non empty (given) clause cl

  if cl can be a premise of the res rule, it tries to resolve
  against any clause in-use.
-}
mtestRes :: Rule
mtestRes tc =
    do
        let distF = distFormula . asSelClause $ tc
        if ( isAtNegLit distF ) then
            do
                candidates <- liftClauseRep $ CR.candidatesToAuxInRes
                mdoRes tc candidates
            else if ( isAtPosLit distF )
                then do
                    candidates <- liftClauseRep $ CR.candidatesToMainInRes
                    mdoRes tc candidates
                else return WRONG_RULE



{----------------------------------------------------------------------------}
{- Here begins disjunction treatment ----------------------------------------}
{----------------------------------------------------------------------------}
{- mtestDis: Given

  - a non-empty (given) clause cl

  tries to apply the DIS rule to the distinguished formula
  in cl, if it succeeds, returns (APPLIED True), since cl will
  always be subsumed by its consequents.
 -}
mtestDis :: Rule
mtestDis tc =
    do
        let cl    = asSelClause tc
        let distF = distFormula cl
        if ( isAtDis distF )
            then do
                let labDisjuncts = listAtDis distF
                let cl'          = toSimpleClause (deleteDist cl)
                let newClause    = [foldr add cl' labDisjuncts]
                mprintDis newClause
                liftStats $ recordFiredRule DIS newClause
                liftClauseRep $ CR.addAllToNew newClause
                return (APPLIED True)
            else return WRONG_RULE


{----------------------------------------------------------------------------}
{- Here begins conjunction treatment ----------------------------------------}
{----------------------------------------------------------------------------}
{- mtestCon: Given

   - a non-empty (given) clause cl

  tries to apply the CON rule to the distinguished formula
  in cl,  if it succeeds, returns (APPLIED True), since cl will
  always be subsumed by its consequents.
-}
mtestCon :: Rule
mtestCon tc =
    do
        let cl    = asSelClause tc
        let distF = distFormula cl
        if ( isAtCon distF )
            then do
                let labConjuncts = listAtCon distF
                let cl'          = toSimpleClause (deleteDist cl)
                let newClauses   = map (flip add cl') labConjuncts
                mprintCon newClauses
                liftStats $ recordFiredRule CON newClauses
                liftClauseRep $ CR.addAllToNew newClauses
                return (APPLIED True)
            else return WRONG_RULE



{----------------------------------------------------------------------------}
{- Here begins the treatment of Box -----------------------------------------}
{----------------------------------------------------------------------------}
{- mdoBox: Given

   - a (given) clause cl, that can be either a main or auxiliary
     premise of the Box rule
   - a list of in-use clauses that can play the opposite role of cl
     in the Box rule

   applies the Box rule between cl and all the matching candidate
   clauses.
-}
mdoBox :: TaggedClause -> [TaggedClause] -> HLRMonad RuleResult
mdoBox tc candidates =
    let {
        cl                = asSelClause tc;
        distF             = distFormula cl;
        distIsMain        = isAtBox distF;
        cl'               = toSimpleClause (deleteDist cl);
        matchingClauses   = filter (matches . distFormula . asSelClause) candidates;
        matches           = both samePrefix sameRelation;
        samePrefix        = ((prefix distF) ==).prefix;
        sameRelation      = (relDistF ==).(relation.removePrefix);
        relDistF          = (relation.removePrefix) distF;
        taggedConsequents = map resolve matchingClauses;
        consequents       = map snd taggedConsequents;
        resolve c         = (tag c, resolve' . asSelClause $ c);
        resolve' d        = add (newF d) (union (toSimpleClause (deleteDist d)) cl');
        newF  d           = consequent distF (distFormula d);
        consequent        = if ( distIsMain )
                                then boxConsequent
                                else flip boxConsequent
    } in do {
        if (null matchingClauses)
            then return NO_MATCH
            else do {
                mprintBox taggedConsequents;
                liftStats $ recordFiredRule BOX consequents;
                liftClauseRep $ CR.addAllToNew consequents;
                return (APPLIED False);
            }
    }


{- mtestBox: Given

  - a non empty (given) clause cl

  if cl can be a premise of the box rule, it tries to apply this rule
  against any clause in-use.
-}
mtestBox :: Rule
mtestBox tc =
    do
        let distF = distFormula . asSelClause $ tc
        if ( isAtBox distF )
            then do
                candidates <- liftClauseRep $ CR.candidatesToAuxInBox
                mdoBox tc candidates
            else if ( isRel distF )
                then do
                    candidates <- liftClauseRep $ CR.candidatesToMainInBox
                    mdoBox tc candidates
                else return WRONG_RULE



{----------------------------------------------------------------------------}
{- Here begins the treatment of diamonds ------------------------------------}
{----------------------------------------------------------------------------}

mtestBoxRes :: Rule
mtestBoxRes tc =
    do
        let cl    = asSelClause tc
        let distF = distFormula cl
        let p     = ((neg distF) ==) . distFormula . asSelClause
        matchingClauses <- liftM (filter p) (liftClauseRep CR.candidatesToMainInBox)
        if ( null matchingClauses )
                then return NO_MATCH
                else do
                    let cl'        = (toSimpleClause . deleteDist) cl
                    let resolvents = map ((cl' `union`).toSimpleClause.deleteDist.asSelClause) matchingClauses
                    liftStats $ recordFiredRule BOXRES resolvents
                    liftClauseRep $ CR.addAllToNew resolvents
                    return (APPLIED False)


{- mtestDia: Given

   - a non-empty (given) cl

  tries to apply the DIA rule to the distinguished formula
  in cl; if it succeeds, returns (APPLIED True), since cl will
  always be subsumed by its consequents (this will also be the
  case if the rule is not fired because of the blocking condition;
  here cl is already subsumed by the rest of the in-use clauses).
-}
mtestDia :: Rule
mtestDia tc =
    do
        let cl    = asSelClause tc
        let distF = distFormula cl
        if ( isAtDia distF && (not . isRel) distF )
            then do
                mtestBoxRes tc
                let n = toNom distF
                let simpleCl'  = toSimpleClause $ deleteDist cl
                let (f1, f2)   = splitDia distF n
                let newClauses = [add f1 simpleCl', add f2 simpleCl']
                mprintDia newClauses
                liftStats $ recordFiredRule DIA newClauses
                liftClauseRep $ CR.addAllToNew newClauses
                return (APPLIED True)
            else return WRONG_RULE


{----------------------------------------------------------------------}
{- The treatment of label reflexivity is done in normalizeClause ------}
{----------------------------------------------------------------------}


{----------------------------------------------------------------------}
{- The treatment of the At rule is done in normalizeClause ------------}
{----------------------------------------------------------------------}


{----------------------------------------------------------------------}
{- Here begins the treatment of paramodulation ------------------------}
{----------------------------------------------------------------------}

{- paramFormula: Given

  - a formula of the form @_i j (an equality)
  - a formula f

  returns f after replacing all appearances of i by j

-}
paramFormula :: Formula -> Formula -> Formula
paramFormula eq f = replaceNom oldNom newNom f
                where oldNom = prefix eq
                      newNom = targetNom eq


{- paramRelFormula: Given

  - a formula of the form @_s t (an equality}
  - a formula of the form @_s<>n (a relation) such that n is
    not an input nominal

  returns the two formulas generated by the PARAM-REL rule

-}
paramRelFormula :: Formula -> Formula -> (Formula,Formula)
paramRelFormula eq rel = (at t (diamond r k), at n k)
                where t  = targetNom eq
                      n  = targetNom rel
                      r  = (relation . removePrefix) rel
                      k  = nom k'
                      k' = toNom (at t ((removePrefix.invToNom) n))


{- paramRuleSideCondition: Given

  - a formula of the form @_s t (an equality)
  - a formula f

  returns True iff f is not a relation or if f is of the form
  @_i<>j and either j is an input nominal or else t is an
  input nominal and j = s.

  This is part of the side condition
  of the (PARAM') rule; the rest of it being s > t and f > @_s t,
  which is assumed to be true.
-}
paramRuleSideCondition :: Formula -> Formula -> Bool
paramRuleSideCondition eq f = (not . isRel) f        ||
                              (isInputNom relTarget) ||
                              (isInputNom  eqTarget && oldNom == relTarget)
         where oldNom    = prefix eq
               eqTarget  = targetNom eq
               relTarget = targetNom f


{- mtestParamAux: Given

  - a non empty (given) clause cl

  if cl can be the auxiliary premise of the PARAM or the PARAM-REL rules,
  it tries to apply these rules against any clause in-use.
-}
mtestParamAux :: Rule
mtestParamAux tc =
    let cl                  = asSelClause tc
        distF               = distFormula cl
        cl'                 = toSimpleClause (deleteDist cl)
        restOfClause d      = (cl' `union` (toSimpleClause (deleteDist d)))
        applyParamRel       = applyParamRel' . asSelClause
        applyParamRel' d    = ((add parRelF1 rest):) . ((add parRelF2 rest):)
              where rest                = restOfClause d
                    (parRelF1,parRelF2) = paramRelFormula distF (distFormula d)
    in if ( isEq distF )
            then do
                    candidatesToMain <- liftClauseRep $ CR.candidatesToMainInParam
                    let oldNom              = prefix distF
                    let isGreaterThanDist   = (LT ==) . (admOrdCmp distF)
                    let matches'            = both (hasNom oldNom) isGreaterThanDist
                    let matches             = matches' . (distFormula . asSelClause)
                    let matchingClauses     = filter matches candidatesToMain
                    if ( null matchingClauses )
                        then return NO_MATCH
                        else do
                                let (params, paramRels) = partition ((paramRuleSideCondition distF) . distFormula . asSelClause) matchingClauses
                                let paramF  d           = paramFormula distF (distFormula d)
                                let applyParam' d       = add (paramF d) (restOfClause d)
                                let applyParam          = applyParam' . asSelClause
                                let paramConsequents    = map applyParam params
                                let newNom              = targetNom distF
                                mprintParamAux oldNom newNom paramConsequents
                                --
                                let paramRelConsequents = foldr applyParamRel [] paramRels
                                mprintParamRelAux oldNom newNom paramRelConsequents
                                -- warning: paramConsequents and paramRelConsequents might be null!
                                liftStats $ recordFiredRule PARAM paramConsequents
                                liftStats $ recordFiredRule PARAMREL paramRelConsequents
                                --
                                let inUseSubsTest       = (subsetEq cl') . toSimpleClause . deleteDist . asSelClause
                                let inUseSubsumed       = filter inUseSubsTest matchingClauses
                                mdisableSubsumedPremises inUseSubsumed
                                --
                                liftClauseRep $ CR.addAllToNew paramConsequents
                                liftClauseRep $ CR.addAllToNew paramRelConsequents
                                return (APPLIED False)
            else return WRONG_RULE




{- mtestParamMain: Given

  - a non empty (given) clause cl

  if cl can be the main premise of the PARAM or PARAM-REL rule, it tries to apply
  this rule against any clause in-use.
-}
mtestParamMain :: Rule
mtestParamMain tc =
    let
        cl                  = asSelClause tc
        distF               = distFormula cl
        cl'                 = toSimpleClause (deleteDist cl);
        restOfClause d      = (cl' `union` (toSimpleClause (deleteDist d)));
        applyParamRel       = applyParamRel' . asSelClause;
        applyParamRel' d    = ((add parRelF1 rest):) . ((add parRelF2 rest):)
                   where  rest                = restOfClause d;
                          (parRelF1,parRelF2) = paramRelFormula (distFormula d) distF;
    in do
        let distContainsPrefix  = flip hasNom distF . prefix
        let isLesserThanDist    = (GT ==) . (admOrdCmp distF)
        let matches'            = both distContainsPrefix isLesserThanDist
        let matches             = matches' . distFormula . asSelClause
        candidatesToAux     <- liftClauseRep $ CR.candidatesToAuxInParam
        let matchingClauses     = filter matches candidatesToAux
        if ( null matchingClauses )
            then return NO_MATCH
            else do
                    let (params,paramRels)  = partition ((flip paramRuleSideCondition distF) . distFormula . asSelClause) matchingClauses
                    let paramF  d           = paramFormula (distFormula d) distF
                    let applyParam' d       = add (paramF d) (restOfClause d)
                    let applyParam          = applyParam' . asSelClause
                    let paramConsequents    = map applyParam params
                    mprintParamMain paramConsequents
                    let paramRelConsequents = foldr applyParamRel [] paramRels
                    mprintParamRelMain paramRelConsequents
                    -- warning: paramConsequents and paramRelConsequents might be null!
                    liftStats $ recordFiredRule PARAM paramConsequents
                    liftStats $ recordFiredRule PARAMREL paramRelConsequents
                    liftClauseRep $ CR.addAllToNew paramConsequents
                    liftClauseRep $ CR.addAllToNew paramRelConsequents

                    let givenSubsTest      = (flip subsetEq cl') . toSimpleClause . deleteDist . asSelClause
                    let givenSubsumed      = any givenSubsTest matchingClauses
                    return (APPLIED givenSubsumed)



{----------------------------------------------------------------------}
{- Here begins the treatment of downarrow -----------------------------}
{----------------------------------------------------------------------}
{- mtestArr: Given

   - a non-empty (given) clause cl

  tries to apply the ARR rule to the distinguished formula in cl; if it
  succeeds, returns (APPLIED True), since cl will always be subsumed by
  its consequent.
 -}
mtestArr :: Rule
mtestArr tc =
    do
        let cl    =  asSelClause tc
        let distF = distFormula cl
        if ( isAtArr distF )
            then do
                let newF      = arrConsequent distF
                let cl'       = toSimpleClause (deleteDist cl)
                let newClause = [add newF cl']
                mprintArr newClause
                liftStats $ recordFiredRule ARR newClause
                liftClauseRep $ CR.addAllToNew newClause
                return $ APPLIED True
            else return WRONG_RULE


{----------------------------------------------------------------------}
{- Here begins the main loop of rule application ----------------------}
{----------------------------------------------------------------------}

{- ruleList:

  This is the list of rules of the calculus, excluding the paramodulation
  rules, which must be handled in a special way (since they can be applied
  to a clause that was also handled by another rule).
-}


ruleList :: Bool -> Bool -> RuleList a
ruleList actModal actDown =
    let {
            fixedRules          = [mtestDis, mtestCon, mtestRes];
            inputDependantRules = concat [modalRules, downRules];
            modalRules          = if actModal then [mtestDia, mtestBox] else [];
            downRules           = if actDown then [mtestArr] else [];
        } in (fixedRules ++ inputDependantRules)

{- runProperRule: Given

  - a clause cl
  - a list of rules l

  runs all the rules in l against cl, until it finds one
  that doesn't return WRONG_RULE. Returns whatever this
  last rule returns.
-}
runProperRule :: TaggedClause -> RuleList a -> HLRMonadFixed a RuleResult

runProperRule _ [] = error ("Error in Resolve.runProperRule: The list of rules cannot be empty.")
runProperRule cl (rule:rules) =
    do {
        ruleResult <- rule cl;
        if ( ruleResult == WRONG_RULE )
            then (runProperRule cl rules)
            else return ruleResult
    }


{- mresolve: Main resolution loop.  Given

  - The list of rules of the calculus
  - The given clause

  Applies the proper rule for the clause (against all the neccesary
  clauses in-use). If the given clause is not subsumed by any of its
  consequents, the paramodulation rules are also applied (if possible)
  and the given clause is moved to in-use. Returns True iff the empty
  clause is derived.
-}
mresolve :: RuleList a -> TaggedClause -> HLRMonadFixed a Bool
mresolve rules tc =
    do {
        -- run the proper rule for this clause (excluding the
        -- paramodulation rules)
        ruleResult <- runProperRule tc rules;

        case ruleResult of {
            EC_DERIVED   -> return True;
            APPLIED True ->
                do {
                    liftStats recordSubsumedGivenClause;
                    return False;
                };
            _            ->
                do {
                   actHybr <- mactHybr;
                   if ( actHybr )
                     then do {
                         paramMainResult <- mtestParamMain tc;
                         if ( paramMainResult == (APPLIED True) )
                             then return ()
                             else do {
                                 mtestParamAux tc;
                                 liftClauseRep $ CR.addToInUse tc;
                             };
                     }
                     else liftClauseRep $ CR.addToInUse tc;

                   return False;
                }
        }
    }


mdisableSubsumedPremises :: [TaggedClause] -> HLRMonad ()
mdisableSubsumedPremises cls =
    if ( null cls )
        then return ()
        else do
            liftClauseRep $ mapM CR.removeFromInUse cls
            liftStats $ recordSubsumedNonGivenPremises cls



{---------------------------------------------------------------------}
{-- Code for Selecting the Given Clause ------------------------------}
{---------------------------------------------------------------------}

{- mselectGiven: Given

Return "the best" clause in Clauses, given the complexity criterium
fixed in the LR monad. Once every 6 cycles, it choses the oldest
formula from Clauses, so that formulas are not delayed for ever.  -}

mselectGiven :: HLRMonad TaggedClause
mselectGiven =
    do
        cy <- mshowCycle
        mupdateCycle
        let choose = if (cy `mod` 6 == 0)
                        then CR.oldestInClauses
                        else CR.minInClauses
        liftClauseRep $ choose


{----------------------------------------------------------------------}
{- Here begins the main loop ------------------------------------------}
{----------------------------------------------------------------------}

{- solve:

   Determines the rules needed and saturates the clauses set. Returns
   True iff the set is satisfiable
-}
solve :: HLRMonad Result
solve =
    do
        actModal <- mactModal
        actDown <- mactDown
        let rules = ruleList actModal actDown
        solveUsing rules

solveUsing :: RuleList a -> HLRMonadFixed a Result
solveUsing rules =
    do
        mprintState
        saturationFound <- liftClauseRep $ CR.nothingInClauses
        if ( saturationFound )
            then do
                    -- satset <- mshowSatSet
                    -- TODO (Activate for Saving the State)
                    -- when (satset) $ do
                    --                    mOut ("Saving the saturated set to satset.sat ...\n")
                    --                    mSave ( (showSave cr) ++"\n")
                    return SAT    -- Input Clause Set Satisfiable
            else do
                    givenClause <- mselectGiven
                    liftStats $ recordGivenClause givenClause
                    mprintGiven givenClause
                    foundContrByRes <- mresolve rules givenClause
                    nextId <- liftClauseRep CR.nextClauseId
                    liftStats $ recordNewClauseRep nextId
                    foundContrByNorm <- liftClauseRep CR.newContainsEmptyClause
                    if ( foundContrByRes || foundContrByNorm )
                        then return UNSAT -- {} Derived by Resolution
                        else do mpurgeAll
                                solveUsing rules