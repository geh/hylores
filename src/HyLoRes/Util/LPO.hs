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

module HyLoRes.Util.LPO(Term(Term), TermStruct(..),
                        lpo_gt_ref, lpo_gt_3, lpo_gt_d, lpo_gt_4,
                        lpo_5,
                        --
                        prop_trichotomy_gt,    prop_trichotomy,
                        prop_irreflexive_gt,   prop_irreflexive,
                        prop_antisymmetric_gt, prop_antisymmetric,
                        prop_transitive_gt,    prop_transitive,
                        prop_subformula_gt,    prop_subformula,
                        prop_same_ordering)

where

import Test.QuickCheck
import Control.Monad(liftM, liftM2, liftM3, liftM4, liftM5)
import Data.List(nub)
import Prelude hiding(lex)

data Term sym = Term sym [Term sym]

instance Show sym => Show (Term sym) where
    showsPrec _ (Term s []) = shows s
    showsPrec _ (Term s ts) = shows s . showString " " . showList ts

instance Eq sym => Eq (Term sym) where
    (Term f ss) == (Term g ts) = (f, ss) == (g, ts)

sym :: Term s -> s
sym (Term s _) = s

subT :: Term s -> [Term s]
subT (Term _ ss) = ss

class Ord sym => TermStruct t sym | t -> sym where
    asTerm :: t -> Term sym

-- This instance is used in the prop_subformula test
instance Ord sym => TermStruct (Term sym) sym where
    asTerm = id

type LPO_GT_Impl = TermStruct t sym => t -> t -> Bool

-- ====================================================================== --
--  MANY OF THE FOLLOWING IMPLEMENTATIONS ARE BASED ON:
--  [1] "Things to know when implementing LPO", Bernd Löchner, ESFOR 2004
-- ====================================================================== --

-------------------------------------------------------------------
-- The standard definition of LPO makes a
-- simple (and extremely inefficient) reference implementation. This
-- roughly lpo_2 from [1]
------------------------------------------------------------------
lpo_gt_ref :: LPO_GT_Impl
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
-- This is the implementation of LPO_3 from [1].
-- More realistic than lpo_ref but still exponential
------------------------------------------------------------------
lpo_gt_3 :: LPO_GT_Impl
lpo_gt_3 t1 t2 = asTerm t1 `lpo` asTerm t2
    where lpo s t
            | (sym s) > (sym t)  && all (s `lpo`) ts    = True
            | (sym s) == (sym t) && lexM s ss ts         = True
            | any (\s_i -> s_i == t || s_i `lpo` t) ss  = True
            | otherwise                                 = False
            where ss = subT s
                  ts = subT t
                  --
          lexM _  []      []     = False
          lexM s (si:ss) (ti:ts) = if si == ti
                                    then lexM s ss ts
                                    else (si `lpo` ti && all (s `lpo`) ts)
          lexM _  _       _      = error "lpo_gt_3: Term arity differs!"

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
lpo_gt_d :: LPO_GT_Impl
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
lpo_gt_4 :: LPO_GT_Impl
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

type LPO_Impl = TermStruct t sym => t -> t -> Ordering

-------------------------------------------------------------------
-- This is the implementation clpo5 from [1]. A polynomial version
-- of a full-ordering based on LPO.
-- The only difference is that (s = t v s > t) was replaced
-- by !(t > s). It might be better to reverse it, whenever testing
-- for equality becomes O(1)
------------------------------------------------------------------
lpo_5 :: LPO_Impl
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

flipOrd :: Ordering -> Ordering
flipOrd EQ = EQ
flipOrd GT = LT
flipOrd LT = GT

-------------------------------------------------------------------
-- Testing of LPO implementations
-------------------------------------------------------------------

newtype TestSym = Sym Int deriving(Eq, Ord, Show)

data TestTerm = F0 Int
              | F1 Int TestTerm
              | F2 Int TestTerm TestTerm
              | F3 Int TestTerm TestTerm TestTerm
              | F4 Int TestTerm TestTerm TestTerm TestTerm
              deriving(Eq, Show)

instance TermStruct TestTerm TestSym where
    asTerm (F0 i)             = Term (Sym $ 5 * i + 0) $ []
    asTerm (F1 i t1)          = Term (Sym $ 5 * i + 1) $ [asTerm t1]
    asTerm (F2 i t1 t2)       = Term (Sym $ 5 * i + 2) $ map asTerm [t1,t2]
    asTerm (F3 i t1 t2 t3)    = Term (Sym $ 5 * i + 3) $ map asTerm [t1,t2,t3]
    asTerm (F4 i t1 t2 t3 t4) = Term (Sym $ 5 * i + 4) $ map asTerm [t1,t2,t3,t4]

instance Arbitrary TestTerm where
    arbitrary   = frequency [(40, liftM  F0 arbitrary),
                             (40, liftM2 F1 arbitrary arbitrary),
                             (15, liftM3 F2 arbitrary arbitrary arbitrary),
                             (03, liftM4 F3 arbitrary arbitrary arbitrary arbitrary),
                             (02, liftM5 F4 arbitrary arbitrary arbitrary arbitrary arbitrary)]
    coarbitrary = undefined

prop_trichotomy_gt :: LPO_GT_Impl -> TestTerm -> TestTerm -> Bool
prop_trichotomy_gt ord s t = (s == t) || (s `ord` t) || (t `ord` s)

prop_trichotomy :: LPO_Impl -> TestTerm -> TestTerm -> Bool
prop_trichotomy ord s t = (s == t) || (s `ord` t /= EQ)


prop_irreflexive_gt :: LPO_GT_Impl -> TestTerm -> Bool
prop_irreflexive_gt ord s = not (s `ord` s)

prop_irreflexive :: LPO_Impl -> TestTerm -> Bool
prop_irreflexive ord s = s `ord` s == EQ


prop_antisymmetric_gt :: LPO_GT_Impl -> TestTerm -> TestTerm -> Bool
prop_antisymmetric_gt ord s t = not (s `ord` t && t `ord` s)

prop_antisymmetric :: LPO_Impl -> TestTerm -> TestTerm -> Bool
prop_antisymmetric ord s t = (s `ord` t) == (flipOrd $ t `ord` s)


prop_transitive_gt :: LPO_GT_Impl -> TestTerm -> TestTerm -> TestTerm -> Property
prop_transitive_gt ord s t r = s `ord` t && t `ord` r ==> s `ord` r

prop_transitive :: LPO_Impl -> TestTerm -> TestTerm -> TestTerm -> Property
prop_transitive ord s t r = s `ord` t == GT && t `ord` r == GT ==> s `ord` r == GT


prop_subformula_gt :: LPO_GT_Impl -> TestTerm -> Bool
prop_subformula_gt ord s = all ((asTerm s) `ord`) (nub $ properSubformulas (asTerm s))
    where properSubformulas t = (subT t) ++ (concatMap properSubformulas (subT t))

prop_subformula :: LPO_Impl -> TestTerm -> Bool
prop_subformula ord s = all (GT ==) . map ((asTerm s) `ord`) . nub $ properSubformulas (asTerm s)
    where properSubformulas t = (subT t) ++ (concatMap properSubformulas (subT t))

prop_same_ordering :: LPO_GT_Impl -> LPO_Impl -> TestTerm -> TestTerm ->Bool
prop_same_ordering ord_gt ord s t = case s `ord` t of
                                      EQ -> s == t
                                      GT -> s `ord_gt` t
                                      LT -> t `ord_gt` s