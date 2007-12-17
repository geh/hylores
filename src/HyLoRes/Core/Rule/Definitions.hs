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
    resPropRule, resBoxRule,
    -- observe there's no need for a resNomRule
    -- since it's just a case of the parNeqRule
    --
    boxRule, boxXRule,
    --
    diaRule, downRule,
    disjRule, conjRule,
    --
    parPropRule, parNegPropRule,
    parBoxRule, parRelRule,
    parEqRule, parNeqRule,
    --
    unit_tests
)

where

import qualified Test.QuickCheck as QC ( label )
import Test.QuickCheck ( Property, Testable, forAll, (==>), arbitrary )
import HyLo.Test       ( UnitTest, TestCase, runTest, runTestWith,
                         Config(..), defaultConfig )
import HyLoRes.Test.AdmOrdering ( Adm4Test )

import HyLoRes.AdmOrdering ( IsAdmOrdering )

import HyLoRes.Formula ( Formula, NomSymbol, RelSymbol,
                         At, Nom, Prop, Neg, Diam, Disj, Conj, Box, Down,
                         Opaque,
                         at, nom, neg, diamond, opaque, onSubf, box,
                         instanceFreeVar, replaceNom,
                         label, boundVar, subf, subfs, flatten,
                         symbol, relSym, invRel,
                         isSkolemNom, toNom, onInvToNom )

import HyLoRes.Formula.Util ( isTrivFalse )

import HyLoRes.Clause             ( Clause(..) )
import HyLoRes.Clause.BasicClause ( BasicClause, union, add, delete, fromList,
                                    isTrivTaut )
import HyLoRes.Clause.FullClause  ( FullClause, distFormula )

import HyLoRes.ClauseSet.InUse ( InUseClauseSet,
                                 clauses, clausesByNom,
                                 nonUnitEqIdx, atNegNomIdx,
                                 atPropIdx,    atNegPropIdx,
                                 atDiaNomIdx,  atDiaNomRevIdx,
                                 atBoxFIdx )

import HyLoRes.Core.Rule.Base
import HyLoRes.Core.Rule.Metadata ( RuleId(..) )

import HyLo.Model     ( (|=), modelFor, valuationFor, worldOf )
import HyLo.Signature ( getSignature, hasInv )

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
        mainPremiseSubsumption = IsSubset `iff` (d `subsetEq` c),
        sidePremiseSubsumption = IsSubset `iff` (c `subsetEq` d),
        emptyClauseWasDerivedB = isEmpty resolvent}


resPropRule :: IsAdmOrdering cmp
            => Rule cmp (Binary (At Nom (Neg Prop)) (At Nom Prop))
resPropRule = BinRule R_ResP
                      res
                      (\mainF -> uncurry clauses (flatten mainF) . atPropIdx)
                      (\sideF -> uncurry clauses (flatten sideF) . atNegPropIdx)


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
        mainPremiseSubsumption = IsSubset `iff` (c `contains` newF &&
                                                 d `subsetEq` c),
        sidePremiseSubsumption = IsSubset `iff` (d `contains` newF &&
                                                 c `subsetEq` d),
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
                   (\mainF -> maybe (const [])
                                    (\invR -> clauses (labelNom   mainF) invR)
                                    (invRel . relSym . subf $ mainF) .
                              atDiaNomRevIdx)


                   (\sideF -> maybe (const [])
                                    (\invR -> clauses (targetNomR sideF) invR)
                                    (invRel . relSym . subf $ sideF) .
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
        mainPremiseSubsumption = Semantic `iff` (d `subsetEq` c),
        sidePremiseSubsumption = None,
        emptyClauseWasDerivedB = False }


parPropRule :: IsAdmOrdering cmp
            => Rule cmp (Binary (At Nom Prop) (At Nom Nom))
parPropRule = BinRule R_ParP
                      par_p
                      (\mainF -> clausesByNom (labelNom mainF) . nonUnitEqIdx)
                      (\sideF -> clausesByNom (labelNom sideF) . atPropIdx)

parNegPropRule ::  IsAdmOrdering cmp
               => Rule cmp (Binary (At Nom (Neg Prop)) (At Nom Nom))
parNegPropRule = BinRule R_ParNegP
                         par_p
                         (\mainF -> clausesByNom (labelNom mainF) .
                                    nonUnitEqIdx)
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
        mainPremiseSubsumption = Semantic `iff` (d `subsetEq` c),
        sidePremiseSubsumption = None,
        emptyClauseWasDerivedB = False}


parBoxRule :: IsAdmOrdering cmp
           => Rule cmp (Binary (At Nom (Box Opaque)) (At Nom Nom))
parBoxRule = BinRule R_ParB
                     par_b
                     (\mainF -> clausesByNom (labelNom mainF) . nonUnitEqIdx)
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
                                -- it makes sense to make this distinction
                                -- only for the paramodulation of equalities
       mainPremiseSubsumption = case (d `subsetEq` c, c `contains` newF) of
                                  (True, False) -> Semantic
                                  (True, True)  -> IsSubset
                                  _             -> None,
       sidePremiseSubsumption = IsSubset `iff` (d `contains` newF &&
                                                c `subsetEq` d),
       emptyClauseWasDerivedB = False}


parEqRule :: IsAdmOrdering cmp
          => Rule cmp (Binary (At Nom Nom) (At Nom Nom))
parEqRule =
    BinRule R_ParEq
            par_eq
            (\mainF iu ->
                 [c | c <- clausesByNom (labelNom mainF) . nonUnitEqIdx $ iu,
                      mainF > distFormula c])
            (\sideF iu ->
                 [c | c <- clausesByNom (labelNom sideF) . nonUnitEqIdx $ iu,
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
     i = targetNomE sideF
 in
    BR{consequentsB           = [consequent],
       mainPremiseSubsumption = Semantic `iff` (d `subsetEq` c),
       sidePremiseSubsumption = IsSubset `iff` (isTrivFalse newF &&
                                                c `subsetEq` d),
       emptyClauseWasDerivedB = isEmpty consequent}

parNeqRule :: IsAdmOrdering cmp
           => Rule cmp (Binary (At Nom (Neg Nom)) (At Nom Nom))
parNeqRule = BinRule R_ParNeq
                     par_neq
                     (\mainF -> clausesByNom (labelNom mainF) . nonUnitEqIdx)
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
     (_,r,k) = flatten mainF
     (_,  i) = flatten sideF
     --
     Just l = onInvToNom k (\atj_diam_f -> toNom $ at i (subf atj_diam_f))
 in
    BR{consequentsB           = [consequent1, consequent2],
       mainPremiseSubsumption = Semantic `iff` (d `subsetEq` c),
       sidePremiseSubsumption = IsSubset `iff` (d `contains` newEq &&
                                                c `subsetEq` d),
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
        mainPremiseSubsumption = Semantic `iff` (d `subsetEq` c),
        sidePremiseSubsumption = None,
        emptyClauseWasDerivedB = False
     }

parRelRule :: IsAdmOrdering cmp
           => Rule cmp (Binary (At Nom (Diam Nom)) (At Nom Nom))
parRelRule = BinRule R_ParR
                     (\(mainF,c) -> if not . isSkolemNom . targetNomR $ mainF
                                      then par_rel_2 (mainF, c)
                                      else par_rel_1 (mainF, c))
                     (\mainF -> clausesByNom (labelNom mainF) . nonUnitEqIdx)
                     (\sideF -> clausesByNom (labelNom sideF) . atDiaNomIdx)


-- --------------------
-- QuickCheck stuff
-- --------------------

prop_isSound_resP  :: NomSymbol Adm4Test
                   -> Formula Adm4Test Prop
                   -> BasicClause Adm4Test
                   -> BasicClause Adm4Test
                   -> Property
prop_isSound_resP i p c d = testSoundnessBin main side (runB resPropRule)
    where main = (at i $ neg p, c)
          side = (at i p, d)

prop_subsIsSound_resP :: NomSymbol Adm4Test
                      -> Formula Adm4Test Prop
                      -> BasicClause Adm4Test
                      -> BasicClause Adm4Test
                      -> Property
prop_subsIsSound_resP i p c d = testSubsBin main side (runB resPropRule)
    where main = (at i $ neg p, c)
          side = (at i p, d)

prop_emptyness_resP :: NomSymbol Adm4Test
                    -> Formula Adm4Test Prop
                    -> BasicClause Adm4Test
                    -> BasicClause Adm4Test
                    -> Bool
prop_emptyness_resP i p c d = testEmptynessBin main side (runB resPropRule)
    where main = (at i $ neg p, c)
          side = (at i p, d)


prop_isSound_resB :: NomSymbol Adm4Test
                  -> RelSymbol Adm4Test
                  -> Formula Adm4Test Opaque
                  -> BasicClause Adm4Test
                  -> BasicClause Adm4Test
                  -> Property
prop_isSound_resB i r f c d = testSoundnessBin main side (runB resBoxRule)
    where main = (at i $ box r f, c)
          side = (at i $ diamond r (neg f), d)

prop_subsIsSound_resB :: NomSymbol Adm4Test
                      -> RelSymbol Adm4Test
                      -> Formula Adm4Test Opaque
                      -> BasicClause Adm4Test
                      -> BasicClause Adm4Test
                      -> Property
prop_subsIsSound_resB i r f c d = testSubsBin main side (runB resBoxRule)
    where main = (at i $ box r f, c)
          side = (at i $ diamond r (neg f), d)


prop_emptyness_resB :: NomSymbol Adm4Test
                    -> RelSymbol Adm4Test
                    -> Formula Adm4Test Opaque
                    -> BasicClause Adm4Test
                    -> BasicClause Adm4Test
                    -> Bool
prop_emptyness_resB i r f c d = testEmptynessBin main side (runB resBoxRule)
    where main = (at i $ box r f, c)
          side = (at i $ diamond r (neg f), d)


prop_isSound_box :: NomSymbol Adm4Test
                 -> RelSymbol Adm4Test
                 -> (Formula Adm4Test Opaque, BasicClause Adm4Test)
                 -> (Formula Adm4Test Nom, BasicClause Adm4Test)
                 -> Property
prop_isSound_box i r (a,c) (j,d) = testSoundnessBin main side (runB boxRule)
    where main = (at i $ box r a, c)
          side = (at i $ diamond r j, d)

prop_subsIsSound_box :: NomSymbol Adm4Test
                     -> RelSymbol Adm4Test
                     -> (Formula Adm4Test Opaque, BasicClause Adm4Test)
                     -> (Formula Adm4Test Nom, BasicClause Adm4Test)
                     -> Property
prop_subsIsSound_box i r (a,c) (j,d) = testSubsBin main side (runB boxRule)
    where main = (at i $ box r a, c)
          side = (at i $ diamond r j, d)

prop_emptyness_box :: NomSymbol Adm4Test
                   -> RelSymbol Adm4Test
                   -> (Formula Adm4Test Opaque, BasicClause Adm4Test)
                   -> (Formula Adm4Test Nom, BasicClause Adm4Test)
                   -> Bool
prop_emptyness_box i r (a,c) (j,d) = testEmptynessBin main side (runB boxRule)
    where main = (at i $ box r a, c)
          side = (at i $ diamond r j, d)


prop_isSound_boxX :: NomSymbol Adm4Test
                  -> RelSymbol Adm4Test
                  -> (Formula Adm4Test Opaque, BasicClause Adm4Test)
                  -> (NomSymbol Adm4Test, BasicClause Adm4Test)
                  -> Property
prop_isSound_boxX i r (a,c) (j,d) = hasInv r ==>
                                    testSoundnessBin main side (runB boxXRule)
    where main        = (at i $ box r a, c)
          side        = (at j $ diamond inv_r (nom i), d)
          Just inv_r  = invRel r

prop_subsIsSound_boxX :: NomSymbol Adm4Test
                      -> RelSymbol Adm4Test
                      -> (Formula Adm4Test Opaque, BasicClause Adm4Test)
                      -> (Formula Adm4Test Nom, BasicClause Adm4Test)
                      -> Property
prop_subsIsSound_boxX i r (a,c) (j,d) = hasInv r ==>
                                        testSubsBin main side (runB boxXRule)
    where main       = (at i $ box r a, c)
          side       = (at i $ diamond inv_r j, d)
          Just inv_r = invRel r

prop_emptyness_boxX :: NomSymbol Adm4Test
                    -> RelSymbol Adm4Test
                    -> (Formula Adm4Test Opaque, BasicClause Adm4Test)
                    -> (Formula Adm4Test Nom, BasicClause Adm4Test)
                    -> Property
prop_emptyness_boxX i r (a,c) (j,d) = hasInv r ==>
                                      testEmptynessBin main side (runB boxXRule)
    where main       = (at i $ box r a, c)
          side       = (at i $ diamond inv_r j, d)
          Just inv_r = invRel r

prop_emptyness_dia :: Formula Adm4Test (At Nom (Diam Opaque))
                   -> BasicClause Adm4Test
                   -> Bool
prop_emptyness_dia f c = testEmptynessUna (f,c) (runU diaRule)


prop_isSound_down :: Formula Adm4Test (At Nom (Down Opaque))
                  -> BasicClause Adm4Test
                  -> Property
prop_isSound_down f c = testSoundnessUna (f,c) (runU downRule)

prop_emptyness_down :: Formula Adm4Test (At Nom (Down Opaque))
                    -> BasicClause Adm4Test
                    -> Bool
prop_emptyness_down f c = testEmptynessUna (f,c) (runU downRule)


prop_isSound_conj :: Formula Adm4Test (At Nom Conj)
                  -> BasicClause Adm4Test
                  -> Property
prop_isSound_conj f c = testSoundnessUna (f,c) (runU conjRule)

prop_emptyness_conj :: Formula Adm4Test (At Nom Conj)
                    -> BasicClause Adm4Test
                    -> Bool
prop_emptyness_conj f c = testEmptynessUna (f,c) (runU conjRule)


prop_isSound_disj :: Formula Adm4Test (At Nom Disj)
                  -> BasicClause Adm4Test
                  -> Property
prop_isSound_disj f c = testSoundnessUna (f,c) (runU disjRule)

prop_emptyness_disj :: Formula Adm4Test (At Nom Disj)
                    -> BasicClause Adm4Test
                    -> Bool
prop_emptyness_disj f c = testEmptynessUna (f,c) (runU disjRule)


prop_isSound_parP :: NomSymbol Adm4Test
                  -> (Formula Adm4Test Prop, BasicClause Adm4Test)
                  -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                  -> Property
prop_isSound_parP i (p,c) (j,d) = testSoundnessBin main side (runB parPropRule)
    where main = (at i p, c)
          side = (at i j, fromList d)

prop_subsIsSound_parP :: NomSymbol Adm4Test
                      -> (Formula Adm4Test Prop, BasicClause Adm4Test)
                      -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                      -> Property
prop_subsIsSound_parP i (p,c) (j,d) = testSubsBin main side (runB parPropRule)
    where main = (at i p, c)
          side = (at i j, fromList d)

prop_emptyness_parP :: NomSymbol Adm4Test
                    -> (Formula Adm4Test Prop, BasicClause Adm4Test)
                    -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                    -> Bool
prop_emptyness_parP i (p,c) (j,d) = testEmptynessBin m s (runB parPropRule)
    where m = (at i p, c)
          s = (at i j, fromList d)


prop_isSound_parNP :: NomSymbol Adm4Test
                   -> (Formula Adm4Test Prop, BasicClause Adm4Test)
                   -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                   -> Property
prop_isSound_parNP i (p,c) (j,d) = testSoundnessBin m s (runB parNegPropRule)
    where m = (at i $ neg p, c)
          s = (at i j, fromList d)

prop_subsIsSound_parNP :: NomSymbol Adm4Test
                       -> (Formula Adm4Test Prop, BasicClause Adm4Test)
                       -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                       -> Property
prop_subsIsSound_parNP i (p,c) (j,d) = testSubsBin m s (runB parNegPropRule)
    where m = (at i $ neg p, c)
          s = (at i j, fromList d)

prop_emptyness_parNP :: NomSymbol Adm4Test
                     -> (Formula Adm4Test Prop, BasicClause Adm4Test)
                     -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                     -> Bool
prop_emptyness_parNP i (p,c) (j,d) = testEmptynessBin m s (runB parNegPropRule)
    where m = (at i $ neg p, c)
          s = (at i j, fromList d)


prop_isSound_parB :: NomSymbol Adm4Test
                  -> (Formula Adm4Test (Box Opaque), BasicClause Adm4Test)
                  -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                  -> Property
prop_isSound_parB i (f,c) (j,d) = testSoundnessBin main side (runB parBoxRule)
    where main = (at i f, c)
          side = (at i j, fromList d)

prop_subsIsSound_parB :: NomSymbol Adm4Test
                      -> (Formula Adm4Test (Box Opaque), BasicClause Adm4Test)
                      -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                      -> Property
prop_subsIsSound_parB i (f,c) (j,d) = testSubsBin main side (runB parBoxRule)
    where main = (at i f, c)
          side = (at i j, fromList d)

prop_emptyness_parB :: NomSymbol Adm4Test
                    -> (Formula Adm4Test (Box Opaque), BasicClause Adm4Test)
                    -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                    -> Bool
prop_emptyness_parB i (f,c) (j,d) = testEmptynessBin main side (runB parBoxRule)
    where main = (at i f, c)
          side = (at i j, fromList d)


prop_emptyness_parR :: NomSymbol Adm4Test
                     -> (Formula Adm4Test (Diam Nom), BasicClause Adm4Test)
                     -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                     -> Bool
prop_emptyness_parR i (f,c) (j,d) = testEmptynessBin m s (runB parRelRule)
    where m = (at i f, c)
          s = (at i j, fromList d)


prop_isSound_parEq :: NomSymbol Adm4Test
                   -> (Formula Adm4Test Nom,BasicClause Adm4Test)
                   -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                   -> Property
prop_isSound_parEq i (j,c) (k,d) = testSoundnessBin main side (runB parEqRule)
    where main = (at i j, c)
          side = (at i k, fromList d)

prop_subsIsSound_parEq :: NomSymbol Adm4Test
                       -> (Formula Adm4Test Nom,BasicClause Adm4Test)
                       -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                       -> Property
prop_subsIsSound_parEq i (j,c) (k,d) = testSubsBin main side (runB parEqRule)
    where main = (at i j, c)
          side = (at i k, fromList d)

prop_emptyness_parEq :: NomSymbol Adm4Test
                     -> (Formula Adm4Test Nom,BasicClause Adm4Test)
                     -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                     -> Bool
prop_emptyness_parEq i (j,c) (k,d) = testEmptynessBin main side (runB parEqRule)
    where main = (at i j, c)
          side = (at i k, fromList d)


prop_isSound_parNeq :: NomSymbol Adm4Test
                    -> (Formula Adm4Test (Neg Nom),BasicClause Adm4Test)
                    -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                    -> Property
prop_isSound_parNeq i (j,c) (k,d) = testSoundnessBin main side (runB parNeqRule)
    where main = (at i j, c)
          side = (at i k, fromList d)

prop_subsIsSound_parNeq :: NomSymbol Adm4Test
                       -> (Formula Adm4Test (Neg Nom),BasicClause Adm4Test)
                       -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                       -> Property
prop_subsIsSound_parNeq i (j,c) (k,d) = testSubsBin main side (runB parNeqRule)
    where main = (at i j, c)
          side = (at i k, fromList d)

prop_emptyness_parNeq :: NomSymbol Adm4Test
                      -> (Formula Adm4Test (Neg Nom),BasicClause Adm4Test)
                      -> (Formula Adm4Test Nom,[Formula Adm4Test (At Nom Nom)])
                      -> Bool
prop_emptyness_parNeq i (j,c) (k,d) = testEmptynessBin m s (runB parNeqRule)
    where m = (at i j, c)
          s = (at i k, fromList d)

testSoundnessUna :: MainPremiseF Adm4Test (At Nom f)
                 -> (MainPremiseF Adm4Test (At Nom f) -> UnaRuleResult Adm4Test)
                 -> Property
testSoundnessUna mp rule =
      forAll (modelFor sig) $ \m ->
       forAll (valuationFor m main) $ \g ->
         forAll (worldOf m) $ \w ->
--             (trace (show (m,g,w,main)) $
           (m,g,w) |= main ==> and [(m,g,w) |= e | e <- cons]
  where main   = uncurry add mp
        sig    = getSignature $ foldr1 union (main:cons)
        cons   = consequentsU result
        result = rule mp


testSoundnessBin :: MainPremiseF Adm4Test (At Nom f)
                 -> SidePremiseF Adm4Test (At Nom g)
                 -> (MainPremiseF Adm4Test (At Nom f)
                  -> SidePremiseF Adm4Test (At Nom g)
                  -> BinRuleResult Adm4Test)
                 -> Property
testSoundnessBin mp sp rule =
      forAll (modelFor sig) $ \m ->
       forAll (valuationFor m main) $ \g ->
         forAll (worldOf m) $ \w ->
           (m,g,w) |= side && (m,g,w) |= main ==> and [(m,g,w) |= e | e <- cons]
  where
        main   = uncurry add mp
        side   = uncurry add sp
        sig    = getSignature $ foldr1 union (main:side:cons)
        cons   = consequentsB result
        result = rule mp sp


testSubsBin :: MainPremiseF Adm4Test (At Nom f)
            -> SidePremiseF Adm4Test (At Nom g)
            -> (MainPremiseF Adm4Test (At Nom f)
             -> SidePremiseF Adm4Test (At Nom g)
             -> BinRuleResult Adm4Test)
            -> Property
testSubsBin (f,c) (f',d) rule =
    (not $ isTrivTaut main) && (not $ isTrivTaut side) &&
    (subs_main /= None || subs_side /= None) ==>
    --
    case (subs_main, subs_side) of
      (None, _) -> side_ok
      (_, None) -> main_ok
      _         -> forAll arbitrary $ \b -> pickPremise b
    --
  where mp        = (f, delete f c)
        sp        = (f', delete f' d)
        main      = uncurry add mp
        side      = uncurry add sp
        sig       = getSignature $ foldr1 union (main:side:cons)
        cons      = consequentsB result
        result    = rule mp sp
        subs_main = mainPremiseSubsumption result
        subs_side = sidePremiseSubsumption result
        --
        pickPremise True  = main_ok
        pickPremise False = side_ok
        --
        main_ok = case subs_main of
                    None      -> QC.label "none(main)" $
                                   not (any (`subset` main) cons)
                    IsSubset  -> QC.label "subset(main)" $
                                   any (`subset` main) cons
                    Semantic  -> QC.label "semantic(main)" $
                                   forAll (modelFor sig) $ \m ->
                                     forAll (valuationFor m main) $ \g ->
                                       forAll (worldOf m) $ \w ->
                                          (m,g,w) |= side &&
                                            and [(m,g,w) |= e | e <- cons] ==>
                                              (m,g,w) |= main
                    ByParUnit -> QC.label "parunit(main)" False
        --
        side_ok = case subs_side of
                    None      -> QC.label "none(side)" $
                                   not $ any (`subset` side) cons
                    IsSubset  -> QC.label "subset(side)" $
                                   any (`subset` side) cons
                    Semantic  -> QC.label "semantic(side)" $
                                   forAll (modelFor sig) $ \m ->
                                     forAll (valuationFor m main) $ \g ->
                                       forAll (worldOf m) $ \w ->
                                         (m,g,w) |= main &&
                                           and [(m,g,w) |= e | e <- cons] ==>
                                             (m,g,w) |= side
                    ByParUnit -> QC.label "parunit(side)" False

testEmptynessUna :: MainPremiseF Adm4Test (At Nom f)
                 -> (MainPremiseF Adm4Test (At Nom f) -> UnaRuleResult Adm4Test)
                 -> Bool
testEmptynessUna mp rule = any isEmpty cons == emptyClauseWasDerivedU result
    where cons   = consequentsU result
          result = rule mp


testEmptynessBin :: MainPremiseF Adm4Test (At Nom f)
                 -> SidePremiseF Adm4Test (At Nom g)
                 -> (MainPremiseF Adm4Test (At Nom f)
                  -> SidePremiseF Adm4Test (At Nom g)
                  -> BinRuleResult Adm4Test)
                 -> Bool
testEmptynessBin mp sp rule = any isEmpty cons == emptyClauseWasDerivedB result
    where cons   = consequentsB result
          result = rule mp sp


unit_tests :: UnitTest
unit_tests = [
    ("resP rule is sound",               runTest prop_isSound_resP),
    ("resP rule subsumption is sound",   runTest prop_subsIsSound_resP),
    ("resP rule emptyness test",         runTest prop_emptyness_resP),
    --
    ("resB rule is sound",               runTest prop_isSound_resB),
    ("resB rule subsumption is sound",   runTest prop_subsIsSound_resB),
    ("resB rule emptyness test",         runTest prop_emptyness_resB),
    --
    ("box rule is sound",                runTest prop_isSound_box),
    ("box rule subsumption is sound",    runHardestTest prop_subsIsSound_box),
    ("box rule emptyness test",          runTest prop_emptyness_box),
    --
    ("boxX rule is sound",               runTest prop_isSound_boxX),
    ("boxX rule subsumption is sound",   runHardestTest prop_subsIsSound_boxX),
    ("boxX rule emptyness test ",        runTest prop_emptyness_boxX),
    --
    -- diam is not sound, but satisfiability preserving. how can we test it?
    --
    ("diam rule emptyness test",         runTest prop_emptyness_dia),
    --
    ("down rule is sound",               runTest prop_isSound_down),
    ("down rule emptyness test",         runTest prop_emptyness_down),
    --
    ("conj rule is sound",               runTest prop_isSound_conj),
    ("conj rule emptyness test",         runTest prop_emptyness_conj),
    --
    ("disj rule is sound",               runTest prop_isSound_disj),
    ("disj rule emptyness test",         runTest prop_emptyness_disj),
    --
    ("parP rule is sound",               runTest prop_isSound_parP),
    ("parP rule subsumption is sound",   runHarderTest prop_subsIsSound_parP),
    ("parP rule emptyness test",         runTest prop_emptyness_parP),
    --
    ("parNP rule is sound",              runTest prop_isSound_parNP),
    ("parNP rule subsumption is sound",  runHarderTest prop_subsIsSound_parNP),
    ("parNP rule emptyness test",        runTest prop_emptyness_parNP),
    --
    ("parB rule is sound",               runTest prop_isSound_parB),
    ("parB rule subsumption is sound",   runHarderTest prop_subsIsSound_parB),
    ("parB rule emptyness test",         runTest prop_emptyness_parB),
    --
    -- parRel is not sound, but satisfiability preserving (at least
    -- if the target rel nom is not an inputNom). how can we test it?
    --
    ("parR rule emptyness test",         runTest prop_emptyness_parR),
    --
    ("parEq rule is sound",              runTest prop_isSound_parEq),
    ("parEq rule subsumption is sound",  runHarderTest prop_subsIsSound_parEq),
    ("parEq rule emptyness test",        runTest prop_emptyness_parEq),
    --
    ("parNeq rule is sound",             runTest prop_isSound_parNeq),
    ("parNeq rule subsumption is sound", runHarderTest prop_subsIsSound_parNeq),
    ("parNeq rule emptyness test",       runTest prop_emptyness_parNeq)
  ]

runHardestTest :: Testable a => a -> TestCase
runHardestTest = runTestWith defaultConfig{configMaxFail = 500000,
                                        configMaxTest = 50,
                                        configSize = f}
    where f = (1 +) . round . (log :: Float -> Float) . fromIntegral

runHarderTest :: Testable a => a -> TestCase
runHarderTest = runTestWith defaultConfig{configMaxFail = 10000}

