{-# OPTIONS_GHC -fglasgow-exts #-}
----------------------------------------------------
--                                                --
-- HyLoRes.Util.LPO:                              --
-- Fast computation of the Lexicographic Path     --
-- Ordering (LPO)                                 --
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

module HyLoRes.Util.LPO(lpo_gt_ref, lpo_gt_d, lpo_gt_4, lpo_5,
                        --
                        prop_trichotomy_lpo_gt_ref,
                        prop_irreflexive_lpo_gt_ref,
                        prop_antisymmetric_lpo_gt_ref,
                        prop_transitive_lpo_gt_ref,
                        prop_subformula_lpo_gt_ref,
                        prop_rewrite_ordering_lpo_gt_ref,
                        --
                        prop_trichotomy_lpo_gt_d,
                        prop_irreflexive_lpo_gt_d,
                        prop_antisymmetric_lpo_gt_d,
                        prop_transitive_lpo_gt_d,
                        prop_subformula_lpo_gt_d,
                        prop_rewrite_ordering_lpo_gt_d,
                        --
                        prop_trichotomy_lpo_gt_4,
                        prop_irreflexive_lpo_gt_4,
                        prop_antisymmetric_lpo_gt_4,
                        prop_transitive_lpo_gt_4,
                        prop_subformula_lpo_gt_4,
                        prop_rewrite_ordering_lpo_gt_4,
                        --
                        prop_trichotomy_lpo_5,
                        prop_irreflexive_lpo_5,
                        prop_antisymmetric_lpo_5,
                        prop_transitive_lpo_5,
                        prop_subformula_lpo_5,
                        prop_rewrite_ordering_lpo_5,
                        prop_same_ordering_lpo_5)

where

import Test.QuickCheck(Property)

import Prelude hiding(lex)

import HyLoRes.Util.Term(asTerm, sym, subT)
import HyLoRes.Util.Ordering


-- ====================================================================== --
--  MANY OF THE FOLLOWING IMPLEMENTATIONS ARE BASED ON:
--  [1] "Things to know when implementing LPO", Bernd Löchner, ESFOR 2004
-- ====================================================================== --

-------------------------------------------------------------------
-- The standard definition of LPO makes a
-- simple (and extremely inefficient) reference implementation. This
-- roughly lpo_2 from [1]
------------------------------------------------------------------
lpo_gt_ref :: TermOrdering_Gt
lpo_gt_ref t1 t2 = asTerm t1 `lpo` asTerm t2
    where lpo s t
            | (sym s) > (sym t)  && all (s `lpo`) ts              = True
            | (sym s) == (sym t) && lex ss ts && all (s `lpo`) ts = True
            | any (\s_i -> s_i == t || s_i `lpo` t) ss            = True
            | otherwise                                           = False
            where ss = subT s
                  ts = subT t
          --
          lex []       []     = False
          lex (si:ss) (ti:ts) = if si == ti then lex ss ts else si `lpo` ti
          lex  _       _      = error "lpo_gt_ref: Term arity differ!"

-------------------------------------------------------------------
-- This is the implementation of LPO in HyLoRes (prior to our
-- reading of [1]).
-- Observe that since we work with ground terms (and a total ordering)
-- the test (s = t V s > t) had been replaced by a (not t > s). However
-- we should prefer the first one whenever the test for equality becoms O(1).
-- Other than that, it is esentially exactly the same algorithm as lpo3
-- (in fact, it is exactly the transformed version of lpo3 that is used
-- in [1] in the presentation of lpo4) and, thus, exponential.
------------------------------------------------------------------
lpo_gt_d :: TermOrdering_Gt
lpo_gt_d t1 t2 = asTerm t1 `lpo` asTerm t2
    where lpo s t
            | sym s >  sym t = all (s `lpo`) ts       || any (not . (t `lpo`)) ss
            | sym s == sym t = isGTLpoComplex s ss ts || any (not . (t `lpo`)) ss
            | otherwise      =                           any (not . (t `lpo`)) ss
                where ss = subT s
                      ts = subT t
          --
          isGTLpoComplex _  []      []      = False
          isGTLpoComplex s (si:ss) (ti:ts) = if si == ti
                                               then isGTLpoComplex s ss ts
                                               else (si `lpo` ti) && all (s `lpo`) ts
          isGTLpoComplex _  _       _       = error "lpo_d: Term arity differs!"

-------------------------------------------------------------------
-- This is the implementation LPO4 from [1]. A polynomial version
-- of LPO. The only difference is that (s = t v s > t) was replaced
-- by !(t > s). It might be better to reverse it, whenever testing
-- for equality becomes O(1)
------------------------------------------------------------------
lpo_gt_4 :: TermOrdering_Gt
lpo_gt_4 t1 t2 = asTerm t1 `lpo` asTerm t2
    where lpo s t
            | sym s >  sym t = all (s `lpo`) ts
            | sym s == sym t = lexMA s t ss ts
            | otherwise      = any (not . (t `lpo`)) ss
                where ss = subT s
                      ts = subT t
          --
          lexMA _ _ []      []      = False
          lexMA s t (si:ss) (ti:ts)
            | si == ti    = lexMA s t ss ts
            | si `lpo` ti = all (s `lpo`) ts
            | otherwise   = any (not . (t `lpo`)) ss
          lexMA _ _ _       _       = error "lpo_gt_4: Term arity differs!"


---------------------------------------------------------------------
-- Full ordering
---------------------------------------------------------------------

-------------------------------------------------------------------
-- This is the implementation clpo5 from [1]. A polynomial version
-- of a full-ordering based on LPO.
-- The only difference is that (s = t v s > t) was replaced
-- by !(t > s). It might be better to reverse it, whenever testing
-- for equality becomes O(1)
------------------------------------------------------------------
lpo_5 :: TermOrdering
lpo_5 t1 t2 = asTerm t1 `lpo` asTerm t2
    where lpo s t
            | sym s == sym t = cLMA s t (subT s) (subT t)
            | sym s >  sym t =           cMA s (subT t)
            | otherwise      = flipOrd $ cMA t (subT s)
          --
          cLMA _ _ []      []      = EQ
          cLMA s t (s':ss) (t':ts) = case s' `lpo_5` t' of
                                        EQ -> cLMA s t ss ts
                                        GT ->           cMA s ts
                                        LT -> flipOrd $ cMA t ss
          cLMA _ _ _       _       = error "`lpo_5: Term arity differs!"
          --
          cMA _ []     = GT
          cMA s (t:ts) = case s `lpo_5` t of
                            GT -> cMA s ts
                            _  -> LT

-------------------------------------------------------------------
-- Testing of LPO implementations
-------------------------------------------------------------------

prop_trichotomy_lpo_gt_ref :: TestTerm -> TestTerm -> Bool
prop_trichotomy_lpo_gt_ref = metaprop_trichotomy_gt lpo_gt_ref

prop_irreflexive_lpo_gt_ref :: TestTerm -> Bool
prop_irreflexive_lpo_gt_ref = metaprop_irreflexive_gt lpo_gt_ref

prop_antisymmetric_lpo_gt_ref :: TestTerm -> TestTerm -> Bool
prop_antisymmetric_lpo_gt_ref = metaprop_antisymmetric_gt lpo_gt_ref

prop_transitive_lpo_gt_ref :: TestTerm -> TestTerm -> TestTerm -> Property
prop_transitive_lpo_gt_ref = metaprop_transitive_gt lpo_gt_ref

prop_subformula_lpo_gt_ref :: TestTerm -> Bool
prop_subformula_lpo_gt_ref = metaprop_subformula_gt lpo_gt_ref

prop_rewrite_ordering_lpo_gt_ref :: Int -> TestTerm -> TestTerm -> TestTerm -> Bool
prop_rewrite_ordering_lpo_gt_ref = metaprop_rewrite_ordering lpo_gt_ref

--

prop_trichotomy_lpo_gt_d :: TestTerm -> TestTerm -> Bool
prop_trichotomy_lpo_gt_d = metaprop_trichotomy_gt lpo_gt_d

prop_irreflexive_lpo_gt_d:: TestTerm -> Bool
prop_irreflexive_lpo_gt_d = metaprop_irreflexive_gt lpo_gt_d

prop_antisymmetric_lpo_gt_d :: TestTerm -> TestTerm -> Bool
prop_antisymmetric_lpo_gt_d = metaprop_antisymmetric_gt lpo_gt_d

prop_transitive_lpo_gt_d :: TestTerm -> TestTerm -> TestTerm -> Property
prop_transitive_lpo_gt_d = metaprop_transitive_gt lpo_gt_d

prop_subformula_lpo_gt_d :: TestTerm -> Bool
prop_subformula_lpo_gt_d = metaprop_subformula_gt lpo_gt_d

prop_rewrite_ordering_lpo_gt_d :: Int -> TestTerm -> TestTerm -> TestTerm -> Bool
prop_rewrite_ordering_lpo_gt_d = metaprop_rewrite_ordering lpo_gt_d

--

prop_trichotomy_lpo_gt_4 :: TestTerm -> TestTerm -> Bool
prop_trichotomy_lpo_gt_4 = metaprop_trichotomy_gt lpo_gt_4

prop_irreflexive_lpo_gt_4 :: TestTerm -> Bool
prop_irreflexive_lpo_gt_4 = metaprop_irreflexive_gt lpo_gt_4

prop_antisymmetric_lpo_gt_4 :: TestTerm -> TestTerm -> Bool
prop_antisymmetric_lpo_gt_4 = metaprop_antisymmetric_gt lpo_gt_4

prop_transitive_lpo_gt_4 :: TestTerm -> TestTerm -> TestTerm -> Property
prop_transitive_lpo_gt_4 = metaprop_transitive_gt lpo_gt_4

prop_subformula_lpo_gt_4 :: TestTerm -> Bool
prop_subformula_lpo_gt_4 = metaprop_subformula_gt lpo_gt_4

prop_rewrite_ordering_lpo_gt_4 :: Int -> TestTerm -> TestTerm -> TestTerm -> Bool
prop_rewrite_ordering_lpo_gt_4 = metaprop_rewrite_ordering lpo_gt_4

--

prop_trichotomy_lpo_5 :: TestTerm -> TestTerm -> Bool
prop_trichotomy_lpo_5 = metaprop_trichotomy lpo_5

prop_irreflexive_lpo_5 :: TestTerm -> Bool
prop_irreflexive_lpo_5 = metaprop_irreflexive lpo_5

prop_antisymmetric_lpo_5 :: TestTerm -> TestTerm -> Bool
prop_antisymmetric_lpo_5 = metaprop_antisymmetric lpo_5

prop_transitive_lpo_5 :: TestTerm -> TestTerm -> TestTerm -> Property
prop_transitive_lpo_5 = metaprop_transitive lpo_5

prop_subformula_lpo_5 :: TestTerm -> Bool
prop_subformula_lpo_5 = metaprop_subformula lpo_5

prop_rewrite_ordering_lpo_5 :: Int -> TestTerm -> TestTerm -> TestTerm -> Bool
prop_rewrite_ordering_lpo_5 = metaprop_rewrite_ordering lpo_5

prop_same_ordering_lpo_5 :: TestTerm -> TestTerm ->Bool
prop_same_ordering_lpo_5 = metaprop_same_ordering lpo_gt_ref lpo_5
