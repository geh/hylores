{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Util.Ordering(TermOrdering, TermOrdering_Gt,
                             flipOrd,
                             --
                             metaprop_trichotomy_gt,    metaprop_trichotomy,
                             metaprop_irreflexive_gt,   metaprop_irreflexive,
                             metaprop_antisymmetric_gt, metaprop_antisymmetric,
                             metaprop_transitive_gt,    metaprop_transitive,
                             metaprop_subformula_gt,    metaprop_subformula,
                             metaprop_rewrite_ordering,
                             metaprop_same_ordering,
                             TestTerm)


where

import Test.QuickCheck(Arbitrary(..), frequency, (==>), Property)
import Data.List(nub)
import Control.Monad(liftM, liftM2, liftM3, liftM4, liftM5)

import HyLoRes.Util.Term(TermStruct, Term(..), asTerm, subT)

type TermOrdering    = (Ord sym, TermStruct t sym) => t -> t -> Ordering
type TermOrdering_Gt = (Ord sym, TermStruct t sym) => t -> t -> Bool

flipOrd :: Ordering -> Ordering
flipOrd EQ = EQ
flipOrd GT = LT
flipOrd LT = GT

-- ============================================= --
--             QuickCheck stuff                  --
-- ============================================= --

metaprop_trichotomy_gt :: Eq t => (t -> t -> Bool) -> t -> t -> Bool
metaprop_trichotomy_gt ord s t = (s == t) || (s `ord` t) || (t `ord` s)

metaprop_trichotomy :: Eq t => (t -> t -> Ordering) -> t -> t -> Bool
metaprop_trichotomy ord s t = (s == t) || (s `ord` t /= EQ)


metaprop_irreflexive_gt :: (t -> t -> Bool) -> t -> Bool
metaprop_irreflexive_gt ord s = not (s `ord` s)

metaprop_irreflexive :: (t -> t -> Ordering) -> t -> Bool
metaprop_irreflexive ord s = s `ord` s == EQ


metaprop_antisymmetric_gt :: (t -> t -> Bool) -> t -> t -> Bool
metaprop_antisymmetric_gt ord s t = not (s `ord` t && t `ord` s)

metaprop_antisymmetric :: (t -> t -> Ordering) -> t -> t -> Bool
metaprop_antisymmetric ord s t = (s `ord` t) == (flipOrd $ t `ord` s)


metaprop_transitive_gt :: (t -> t -> Bool) -> t -> t -> t -> Property
metaprop_transitive_gt ord s t r = s `ord` t && t `ord` r ==> s `ord` r

metaprop_transitive :: (t -> t -> Ordering) -> t -> t -> t -> Property
metaprop_transitive ord s t r = s `ord` t == GT && t `ord` r == GT ==> s `ord` r == GT


metaprop_subformula_gt :: (TermStruct t sym, Ord sym) => (Term sym -> Term sym -> Bool) -> t -> Bool
metaprop_subformula_gt ord s = all ((asTerm s) `ord`) (nub $ properSubformulas (asTerm s))
    where properSubformulas t = (subT t) ++ (concatMap properSubformulas (subT t))

metaprop_subformula :: (TermStruct t sym, Ord sym) => (Term sym -> Term sym -> Ordering) -> t -> Bool
metaprop_subformula ord s = all (GT ==) . map ((asTerm s) `ord`) . nub $ properSubformulas (asTerm s)
    where properSubformulas t = (subT t) ++ (concatMap properSubformulas (subT t))


metaprop_rewrite_ordering :: (TermStruct t sym, Ord sym, Eq r) => (Term sym -> Term sym -> r) -> Int -> t -> t -> t -> Bool
metaprop_rewrite_ordering ord pos t s1 s2 = term_s1 `ord` term_s2 ==
                                            (replace pos term_t term_s1) `ord` (replace pos term_t term_s2)
    where term_t  = asTerm t
          term_s1 = asTerm s1
          term_s2 = asTerm s2

replace :: Int -> Term sym -> Term sym -> Term sym
replace 0  _           t = t
replace _ (Term _ [])  t = t
replace n (Term s [x]) t = Term s [replace (n `div` 2) x t]
replace n (Term s ts)  t = Term s $ concat [first, [replace n' t_p t], rest]
    where (n', p)          = n `divMod` length ts
          (first,t_p:rest) = splitAt p ts


metaprop_same_ordering :: Eq t => (t -> t -> Bool) -> (t -> t -> Ordering) -> t -> t ->Bool
metaprop_same_ordering ord_gt ord s t = case s `ord` t of
                                      EQ -> s == t
                                      GT -> s `ord_gt` t
                                      LT -> t `ord_gt` s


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
