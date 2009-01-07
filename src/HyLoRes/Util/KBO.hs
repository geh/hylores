----------------------------------------------------
--                                                --
-- HyLoRes.Util.LPO:                              --
-- Fast computation of the Lexicographic Path     --
-- Ordering (LPO)                                 --
--                                                --
----------------------------------------------------

module HyLoRes.Util.KBO ( Weighted(..), kbo_ref, kbo_fast,
                          --
                          unit_tests )

where

import HyLoRes.Util.Term
import HyLoRes.Util.Ordering

import HyLo.Test
import Test.QuickCheck

class Weighted a where
    weight :: a -> Int

phi :: Weighted sym => Term sym -> Int
phi t = weight (sym t) + sum (map phi $ subT t)

-- ====================================================================== --
--  MANY OF THE FOLLOWING IMPLEMENTATIONS ARE BASED ON:
--  [1] "Things to know when implementing KBO", Bernd Löchner, JAR 2006
-- ====================================================================== --

-------------------------------------------------------------------
-- The standard definition of KBO makes a simple  reference implementation.
-- This is roughly kbo_1 from [1], compairing phi(s) and phi(t) once
------------------------------------------------------------------

kbo_ref :: (Weighted sym, Ord sym, TermStruct t sym) => t -> t -> Ordering
kbo_ref t1 t2 = asTerm t1 `kbo` asTerm t2
  where kbo s t = case compare (phi s) (phi t) of
                    EQ -> case compare (sym s) (sym t) of
                            EQ -> case nonEQ $ zipWith kbo (subT s) (subT t) of
                                    []  -> EQ
                                    r:_ -> r
                            r  -> r
                    r -> r
        --
        nonEQ = filter (EQ /=)

-------------------------------------------------------------------
-- This is roughly tckbo_3 from [1] 
------------------------------------------------------------------

kbo_fast :: (Weighted sym, Ord sym, TermStruct t sym) => t -> t -> Ordering
kbo_fast t1 t2 = snd $ kbo (asTerm t1) (asTerm t2) 0
  where kbo s t wb_i = case compare wb_f 0 of
                         EQ  -> case compare (sym s) (sym t) of
                                  EQ  -> (wb_f, lex_res)
                                  res -> (wb_f, res)
                         res -> (wb_f, res)
                        
          where wb_f            = wb_s + weight (sym s) - weight (sym t)
                (wb_s, lex_res) = if sym s == sym t then
                                    kbolex (subT s) (subT t) wb_i
                                  else
                                    (wb_i + sum_phi (subT s) - sum_phi (subT t),
                                     error $ "lex_res shouldn't be used! ")
                sum_phi         = sum . map phi 
                kbolex [] [] wb = (wb, EQ)
                kbolex (x:xs) (y:ys) wb = case kbo x y wb of
                                            (wb', EQ)  -> kbolex xs ys wb'
                                            (wb', res) -> (wb' + sum_phi xs
                                                               - sum_phi ys,res)
                kbolex _ _ _            = error "kbolex: wrong arity"

-------------------------------------------------------------------
-- Testing of KBO implementations
-------------------------------------------------------------------

instance Weighted TestSym where
    weight (Sym i) = abs i

prop_trichotomy_kbo_ref :: TestTerm -> TestTerm -> Bool
prop_trichotomy_kbo_ref = metap_trichotomy kbo_ref

prop_irreflexive_kbo_ref :: TestTerm -> Bool
prop_irreflexive_kbo_ref = metap_irreflexive kbo_ref

prop_antisymmetric_kbo_ref :: TestTerm -> TestTerm -> Bool
prop_antisymmetric_kbo_ref = metap_antisymmetric kbo_ref

prop_transitive_kbo_ref :: TestTerm -> TestTerm -> TestTerm -> Property
prop_transitive_kbo_ref = metap_transitive kbo_ref

prop_subformula_kbo_ref :: TestTerm -> Bool
prop_subformula_kbo_ref = metap_subformula kbo_ref

prop_rewrite_ordering_kbo_ref :: Int -> TestTerm -> TestTerm -> TestTerm -> Bool
prop_rewrite_ordering_kbo_ref = metap_rewrite_ordering kbo_ref

prop_trichotomy_kbo_fast :: TestTerm -> TestTerm -> Bool
prop_trichotomy_kbo_fast = metap_trichotomy kbo_fast

prop_irreflexive_kbo_fast :: TestTerm -> Bool
prop_irreflexive_kbo_fast = metap_irreflexive kbo_fast

prop_antisymmetric_kbo_fast :: TestTerm -> TestTerm -> Bool
prop_antisymmetric_kbo_fast = metap_antisymmetric kbo_fast

prop_transitive_kbo_fast :: TestTerm -> TestTerm -> TestTerm -> Property
prop_transitive_kbo_fast = metap_transitive kbo_fast

prop_subformula_kbo_fast :: TestTerm -> Bool
prop_subformula_kbo_fast = metap_subformula kbo_fast

prop_rewrite_ordering_kbo_fast::Int -> TestTerm -> TestTerm -> TestTerm -> Bool
prop_rewrite_ordering_kbo_fast = metap_rewrite_ordering kbo_fast


prop_same_ordering_kbo_fast :: TestTerm -> TestTerm -> Bool
prop_same_ordering_kbo_fast s t = kbo_ref s t == kbo_fast s t

unit_tests :: UnitTest
unit_tests = [
    ("trichotomy      - kbo ref", runTest prop_trichotomy_kbo_ref),
    ("irreflexive     - kbo ref", runTest prop_irreflexive_kbo_ref),
    ("antisymmetric   - kbo ref", runTest prop_antisymmetric_kbo_ref),
    ("transitive      - kbo ref", runTest prop_transitive_kbo_ref),
    ("subformula prop - kbo ref", runTest prop_subformula_kbo_ref),
    ("rewrite ord     - kbo ref", runTest prop_rewrite_ordering_kbo_ref),
    --
    ("trichotomy      - kbo fast", runTest prop_trichotomy_kbo_fast),
    ("irreflexive     - kbo fast", runTest prop_irreflexive_kbo_fast),
    ("antisymmetric   - kbo fast", runTest prop_antisymmetric_kbo_fast),
    ("transitive      - kbo fast", runTest prop_transitive_kbo_fast),
    ("subformula prop - kbo fast", runTest prop_subformula_kbo_fast),
    ("rewrite ord     - kbo fast", runTest prop_rewrite_ordering_kbo_fast),
    --
    ("kbo_fast == kbo_ref",       runTest prop_same_ordering_kbo_fast)
  ]
