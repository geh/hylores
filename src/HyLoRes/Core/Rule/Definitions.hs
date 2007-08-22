----------------------------------------------------
--                                                --
-- HyLoRes.Core.Rule.Base:                        --
-- The implementation of all the rules of the     --
-- calculus                                       --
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
module HyLoRes.Core.Rule.Definitions (
    -- Rules
    resPropRule, resNomRule, resBoxRule,
    --
    boxRule, boxXRule,
    --
    diaRule, downRule,
    disjRule, conjRule,
    --
    parPropRule, parNegPropRule,
    parBoxRule, parRelRule,
    parEqRule, parNeqRule
)

where

import HyLoRes.AdmOrdering ( IsAdmOrdering )

import HyLoRes.Formula ( Formula, NomSymbol,
                         At, Nom, Prop, Neg, Diam, Disj, Conj, Box, Down,
                         Opaque,
                         at, nom, neg, diamond, opaque, onSubf,
                         instanceFreeVar, replaceNom,
                         label, boundVar, subf, subfs, flatten,
                         symbol, relSym, inv,
                         isInputNom, toNom, onInvToNom )

import HyLoRes.Formula.Util ( isTrivFalse )

import HyLoRes.Clause  ( Clause(isEmpty, subsetEq, contains) )
import HyLoRes.Clause.BasicClause ( union, add, fromList )
import HyLoRes.Clause.FullClause  ( FullClause, distFormula )

import HyLoRes.ClauseSet.InUse ( InUseClauseSet,
                                 clauses, clausesByNom,
                                 atNomIdx,    atNegNomIdx,
                                 atPropIdx,   atNegPropIdx,
                                 atDiaNomIdx, atDiaNomRevIdx,
                                 atBoxFIdx )

import HyLoRes.Core.Rule.Base
import HyLoRes.Core.Rule.Metadata ( RuleId(..) )


labelNom :: Formula cmp (At Nom f) -> NomSymbol cmp
labelNom = symbol . label

targetNomR :: Formula cmp (At Nom (Diam Nom)) -> NomSymbol cmp
targetNomR = symbol . subf . subf


{-------- The resolution rule -----------------}

res :: IsAdmOrdering cmp
    => MainPremiseF  cmp (At Nom a)
    -> SidePremiseF  cmp (At Nom b)
    -> BinRuleResult cmp

res             (_, c)     (_, d)      =
              -----------------------
 let resolvent =  c `union` d
 in
     BR{consequentsB           = [resolvent],
        mainPremiseWasSubsumed = d `subsetEq` c,
        sidePremiseWasSubsumed = c `subsetEq` d,
        emptyClauseWasDerivedB = isEmpty resolvent}


resPropRule :: IsAdmOrdering cmp
            => Rule cmp (Binary (At Nom (Neg Prop)) (At Nom Prop))
resPropRule = BinRule R_ResP
                      res
                      (\mainF -> uncurry clauses (flatten mainF) . atPropIdx)
                      (\sideF -> uncurry clauses (flatten sideF) . atNegPropIdx)


resNomRule :: IsAdmOrdering cmp
           => Rule cmp (Binary (At Nom (Neg Nom)) (At Nom Nom))
resNomRule  = BinRule R_ResN
                      res
                      (\mainF ->  uncurry clauses (flatten mainF) . atNomIdx)
                      (\sideF -> uncurry clauses (flatten sideF) . atNegNomIdx)


resBoxRule :: IsAdmOrdering cmp
           => Rule cmp (Binary (At Nom (Box Opaque)) (At Nom (Diam a)))
resBoxRule = BinRule R_ResB
                     res
                     (\_     -> const [])
                     (\sideF -> let negB  = neg . onSubf (onSubf opaque)
                                    (i,r) = (labelNom sideF,
                                             relSym . subf $ sideF)
                                in filter (((negB sideF) ==) . distFormula) .
                                   clauses i r . atBoxFIdx)


{---------- The BOX (elimination) rules ------------}

boxUsing :: IsAdmOrdering cmp
         => (Formula cmp (At Nom (Diam Nom)) -> NomSymbol cmp)
         -> MainPremiseF cmp (At Nom (Box Opaque))
         -> SidePremiseF cmp (At Nom (Diam Nom))
         -> BinRuleResult cmp
boxUsing f          (mainF, c) (sideF, d)     =
                 ----------------------------
 let consequent =   newF `add` (c `union` d)
     --
     newF       = at (f sideF) (subf . subf $ mainF)
 in
     BR{consequentsB            = [consequent],
        mainPremiseWasSubsumed = c `contains` newF && d `subsetEq` c,
        sidePremiseWasSubsumed = d `contains` newF && c `subsetEq` c,
        emptyClauseWasDerivedB = isEmpty c && isEmpty d && isTrivFalse newF}


boxRule :: IsAdmOrdering cmp
        => Rule cmp (Binary (At Nom (Box Opaque)) (At Nom (Diam Nom)))
boxRule = BinRule R_Box
                  (boxUsing targetNomR)
                  (\mainF -> clauses (labelNom mainF) (relSym . subf $ mainF) .
                             atDiaNomIdx)
                  (\sideF -> clauses (labelNom sideF) (relSym . subf $ sideF) .
                             atBoxFIdx)

boxXRule :: IsAdmOrdering cmp
         => Rule cmp (Binary (At Nom (Box Opaque)) (At Nom (Diam Nom)))
boxXRule = BinRule R_BoxX
                   (boxUsing labelNom)
                   (\mainF -> clauses (labelNom   mainF)
                                      (inv . relSym . subf $ mainF) .
                              atDiaNomRevIdx)
                      (\sideF -> clauses (targetNomR sideF)
                                         (inv . relSym . subf $ sideF) .
                                 atBoxFIdx)


{------------- The rule for splitting diamonds -----------}

dia :: IsAdmOrdering cmp
    => MainPremiseF cmp (At Nom (Diam Opaque))
    -> UnaRuleResult cmp

dia                 (mainF, c)    =
                 ----------------
 let conseq1 =    newRel `add` c
     conseq2 =    atF    `add` c
     --
     newRel  = onSubf (onSubf (\_ -> nom j)) mainF
     atF     = at j (subf . subf $ mainF)
     --
     j       = toNom mainF
 in
    UR{consequentsU           = [conseq1, conseq2],
       emptyClauseWasDerivedU = isEmpty c && isTrivFalse atF}


diaRule :: IsAdmOrdering cmp
        => Rule cmp (Unary (At Nom (Diam Opaque)))
diaRule = UnaryRule R_Dia dia


{------------- The rule for removing downarrows -----------}

down :: IsAdmOrdering cmp
     => MainPremiseF cmp (At Nom (Down Opaque))
     -> UnaRuleResult cmp
down                (mainF, c)    =
                  -------------
 let consequent = newF `add` c
     --
     newF = doReplacement `onSubf` mainF
     doReplacement f = instanceFreeVar (boundVar f) (labelNom mainF) (subf f)
     --
 in UR{consequentsU           = [consequent],
       emptyClauseWasDerivedU = isEmpty consequent}


downRule :: IsAdmOrdering cmp
         => Rule cmp (Unary (At Nom (Down Opaque)))
downRule = UnaryRule R_Down down



{------------- The rule for disjunctions ------------}

disj :: IsAdmOrdering cmp
     => MainPremiseF cmp (At Nom Disj)
     -> UnaRuleResult cmp

disj                  (mainF, c)    =
                   ---------------
 let consequent =  newFs `union` c
     --
     newFs = fromList [at (labelNom mainF) f | f <- subfs (subf mainF)]
 in
     UR{consequentsU           = [consequent],
        emptyClauseWasDerivedU = isEmpty consequent}


disjRule :: IsAdmOrdering cmp
         => Rule cmp (Unary (At Nom Disj))
disjRule = UnaryRule R_Disj disj


{------------- The rule for conjunctions ------------}

conj :: IsAdmOrdering cmp
     => MainPremiseF cmp (At Nom Conj)
     -> UnaRuleResult cmp

conj                  (mainF, c)    =
                   ------------------
 let consequents =  [at i f `add` c | f <- subfs (subf mainF)]
     --
     i = labelNom mainF
 in
     UR{consequentsU           = consequents,
        emptyClauseWasDerivedU = isEmpty c && any isEmpty consequents}


conjRule :: IsAdmOrdering cmp
         => Rule cmp (Unary (At Nom Conj))
conjRule = UnaryRule R_Conj conj

{- =============== Paramodulation rules begin here ============== -}

targetNomE :: Formula cmp (At Nom Nom) -> NomSymbol cmp
targetNomE = symbol . subf

{----------- Paramodulation against a unit equality clause -----------}

{-
par_unit :: IsAdmOrdering cmp
         => MainPremiseF cmp (At Nom f)
         -> SidePremiseF cmp (At Nom Nom)
         -> BinRuleResult cmp

par_unit            (mainF, c)   (sideF, _)     =
                  ----------------------------
 let consequent =   doPar mainF `add` doPar_c
     --
     doPar_c = fromList [doPar f | f <- toFormulaList c]
     --
     doPar = uncurry replaceNom (flatten sideF)
 in
     BR{consequentsB = [consequent],
        mainPremiseWasSubsumed = True,
        sidePremiseWasSubsumed = False,
        emptyClauseWasDerivedB = isEmpty consequent}

parUnitRule :: IsAdmOrdering cmp
            => Rule cmp (Binary (At Nom Opaque) (At Nom Nom))
parUnitRule = BinaryRule R_ParUnit
                         par_unit
                         (\mainF -> filter (\c -> mainF > distFormula c) .
                                  clausesByNom (labelNom mainF) . atNomUnitIdx)
                         (\distF iu -> [c | c <- allClauses iu,
                                            (labelNom distF) `Set.member` c,
                                            distFormula c > distF])
-}


{----------- Paramodulation on the labels of propositions -------------}

-- par_p: Labelled paramodulation on labels,
--        no contradiction can be derived
par_p :: IsAdmOrdering cmp
      => MainPremiseF cmp (At Nom f)
      -> SidePremiseF cmp (At Nom Nom)
      -> BinRuleResult cmp

par_p                (mainF, c)   (sideF, d)     =
                   ---------------------------
 let consequent =    newF `add` (c `union` d)
     --
     newF = at (targetNomE sideF)  (subf mainF)
 in
     BR{consequentsB = [consequent],
        mainPremiseWasSubsumed = d `subsetEq` c,
        sidePremiseWasSubsumed = False,
        emptyClauseWasDerivedB = False }


parPropRule :: IsAdmOrdering cmp
            => Rule cmp (Binary (At Nom Prop) (At Nom Nom))
parPropRule = BinRule R_ParP
                      par_p
                      (\mainF -> clausesByNom (labelNom mainF) . atNomIdx)
                      (\sideF -> clausesByNom (labelNom sideF) . atPropIdx)

parNegPropRule ::  IsAdmOrdering cmp
               => Rule cmp (Binary (At Nom (Neg Prop)) (At Nom Nom))
parNegPropRule = BinRule R_ParNegP
                         par_p
                         (\mainF -> clausesByNom (labelNom mainF) . atNomIdx)
                         (\sideF -> clausesByNom (labelNom sideF) .
                                    atNegPropIdx)


{------------------------- Paramodulation on boxes  --------------------------}
{----- (only labels are matched, but all the occurrences are replaced) -------}

par_b :: IsAdmOrdering cmp
      => MainPremiseF cmp (At Nom (Box Opaque))
      -> SidePremiseF cmp (At Nom Nom)
      -> BinRuleResult cmp

par_b                (mainF, c)   (sideF, d)     =
                   ---------------------------
 let consequent =    newF `add` (c `union` d)
     --
     newF = replaceNom (labelNom sideF) (targetNomE sideF) mainF
 in
     BR{consequentsB           = [consequent],
        mainPremiseWasSubsumed = d `subsetEq` c,
        sidePremiseWasSubsumed = False,
        emptyClauseWasDerivedB = False}


parBoxRule :: IsAdmOrdering cmp
           => Rule cmp (Binary (At Nom (Box Opaque)) (At Nom Nom))
parBoxRule = BinRule R_ParB
                     par_b
                     (\mainF -> clausesByNom (labelNom mainF) . atNomIdx)
                     (\sideF -> clausesByNom (labelNom sideF) . atBoxFIdx)


{------------ Labelled paramodulation on equalities ------------}

par_eq :: IsAdmOrdering cmp
       => MainPremiseF cmp (At Nom Nom)
       -> SidePremiseF cmp (At Nom Nom)
       -> BinRuleResult cmp

par_eq              (mainF, c) (sideF, d)         =
                  ----------------------------   (mainF > sideF)
 let consequent =   newF `add` (c `union` d)
     --
     newF = at i (subf mainF)
     --
     i = targetNomE sideF
 in
    BR{consequentsB           = [consequent],
       mainPremiseWasSubsumed = d `subsetEq` c,
       sidePremiseWasSubsumed = d `contains` newF &&
                                c `subsetEq` d,
       emptyClauseWasDerivedB = False}


parEqRule :: IsAdmOrdering cmp
          => Rule cmp (Binary (At Nom Nom) (At Nom Nom))
parEqRule =
    BinRule R_ParEq
            par_eq
            (\mainF iu ->
                 [c | c <- clausesByNom (labelNom mainF) . atNomIdx $ iu,
                      mainF > distFormula c])
            (\sideF iu ->
                 [c | c <- clausesByNom (labelNom sideF) . atNomIdx $ iu,
                      distFormula c > sideF])

{------------ Labelled paramodulation on inequalities ------------}

par_neq :: IsAdmOrdering cmp
        => MainPremiseF cmp (At Nom (Neg Nom))
        -> SidePremiseF cmp (At Nom Nom)
        -> BinRuleResult cmp

par_neq            (mainF, c)   (sideF, d)     =
                  ---------------------------
 let consequent =   newF `add` (c `union` d)
     --
     newF = at i (subf mainF)
     --
     i = labelNom sideF
 in
    BR{consequentsB           = [consequent],
       mainPremiseWasSubsumed = d `subsetEq` c,
       sidePremiseWasSubsumed = isTrivFalse newF &&
                                c `subsetEq` d,
       emptyClauseWasDerivedB = isEmpty consequent}

parNeqRule :: IsAdmOrdering cmp
           => Rule cmp (Binary (At Nom (Neg Nom)) (At Nom Nom))
parNeqRule = BinRule R_ParNeq
                     par_neq
                     (\mainF -> clausesByNom (labelNom mainF) . atNomIdx)
                     (\sideF -> clausesByNom (labelNom sideF) . atNegNomIdx)


{-------- Labelled paramodulation on relations ------}

par_rel_1 :: IsAdmOrdering cmp
          => MainPremiseF cmp (At Nom (Diam Nom))
          -> SidePremiseF cmp (At Nom Nom)
          -> BinRuleResult cmp
par_rel_1             (mainF, c)   (sideF, d)      =
                    --------------------------- (level(target (mainF)) > 0)
 let consequent1 =   newRel `add` c_union_d
     consequent2 =   newEq  `add` c_union_d
     --
     c_union_d = c `union` d
     --
     newRel = at i (diamond r $ nom l)
     newEq  = at k (nom l)
     --
     (j,r,k) = flatten mainF
     (_,  i) = flatten sideF
     --
     Just l = onInvToNom j (\atj_diam_f -> toNom $ at i (subf atj_diam_f))
 in
    BR{consequentsB           = [consequent1, consequent2],
       mainPremiseWasSubsumed = d `subsetEq` c,
       sidePremiseWasSubsumed = d `contains` newEq &&
                                c `subsetEq` d,
       emptyClauseWasDerivedB = False}


par_rel_2 :: IsAdmOrdering cmp
          => MainPremiseF cmp (At Nom (Diam Nom))
          -> SidePremiseF cmp (At Nom Nom)
          -> BinRuleResult cmp
par_rel_2             (mainF, c)   (sideF, d)      =
                    --------------------------- (level(target (mainF)) = 0)
 let consequent =     newF `add` (c `union` d)
     --
     newF = replaceNom i j mainF
     --
     (i,j) = flatten sideF
 in
     BR{consequentsB           = [consequent],
        mainPremiseWasSubsumed = d `subsetEq` c,
        sidePremiseWasSubsumed = False,
        emptyClauseWasDerivedB = False
     }

parRelRule :: IsAdmOrdering cmp
           => Rule cmp (Binary (At Nom (Diam Nom)) (At Nom Nom))
parRelRule = BinRule R_ParR
                     (\(mainF,c) -> if isInputNom . targetNomR $ mainF
                                      then par_rel_2 (mainF, c)
                                      else par_rel_1 (mainF, c))
                     (\mainF -> clausesByNom (labelNom mainF) . atNomIdx)
                     (\sideF -> clausesByNom (labelNom sideF) . atDiaNomIdx)
