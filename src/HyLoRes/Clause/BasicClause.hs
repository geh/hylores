----------------------------------------------------
--                                                --
-- HyLoRes.Clause.BasicClause.hs:                 --
-- A clause formed of formulas with no            --
-- additional information nor optimized           --
-- operations                                     --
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
module HyLoRes.Clause.BasicClause(BasicClause,
                                  emptyClause, singletonClause, add, delete, union,
                                  fromList, fromOrdList, normalize,
                                  -- QuickCheck testcases
                                  prop_mergesOneDiamond, prop_mergesManyDiamonds)
where

import Test.QuickCheck(Arbitrary(..))

import Control.Monad(liftM)
import Control.Monad.Identity(runIdentity)

import Data.List(partition, foldl', foldl1', nubBy)

import Data.Set(Set)
import qualified Data.Set as Set(empty, singleton, insert, delete, union,
                                 partition,
                                 null, size,
                                 member, isProperSubsetOf, isSubsetOf,
                                 toList, toAscList, fromList, fromAscList)

import qualified Data.Map as Map(elems)

import HyLoRes.Util.Classify(classifySetBy, criteria3)

import HyLoRes.Formula(Formula, Nominal, Rel,
                       family, familyIs,
                       at, inputNom, taut, disj, diamond, diamondInv,
                       prefix, relation, modality, removeModality, removePrefix,
                       isComplementaryLiteralOf,
                       atFormulaList,
                       admOrdGT)
import HyLoRes.Formula.Family(FormulaFamily(TrivTrue, TrivFalse), isAtNegLit, isAComplexDia)

import HyLoRes.Clause(Clause(..))

newtype BasicClause = BasicClause{toFormulaSet :: Set Formula} deriving(Eq)

instance Clause BasicClause where
    isEmpty       = Set.null . toFormulaSet
    size          = Set.size . toFormulaSet

    contains      = flip Set.member . toFormulaSet
    subset   c c' = (toFormulaSet c) `Set.isProperSubsetOf` (toFormulaSet c')
    subsetEq c c' = (toFormulaSet c) `Set.isSubsetOf` (toFormulaSet c')

    maxFormula    = foldl1' (\a b -> if admOrdGT a b then a else b) . Set.toList . toFormulaSet

    toFormulaList    = Set.toList . toFormulaSet
    toAscFormulaList = Set.toAscList . toFormulaSet

instance Ord BasicClause where
    compare c1 c2 = compareSortedLists (toAscFormulaList c1) (toAscFormulaList c2)
        where compareSortedLists  []     []    = EQ
              compareSortedLists  _      []    = GT
              compareSortedLists  []     _     = LT
              compareSortedLists (x:xs) (y:ys) = case compare x y of
                                                   LT -> LT
                                                   EQ -> compare xs ys
                                                   GT -> GT

instance Show BasicClause where
    showsPrec _ = showList . toAscFormulaList

emptyClause :: BasicClause
emptyClause   = BasicClause Set.empty

{-
    Creates a singleton clause only if the formula is not trivially false
   (the empty clause is generated, otherwise) 
-}
singletonClause :: Formula -> BasicClause
singletonClause f = if isAcceptable f
                        then BasicClause . Set.singleton $ f
                        else emptyClause

{-
    Adds a formula to the clause, only if is not trivially false
-}
add :: Formula -> BasicClause -> BasicClause
add f = modifyFormulaSet $ if isAcceptable f then Set.insert f else id

union :: BasicClause -> BasicClause -> BasicClause
union c = modifyFormulaSet (Set.union . toFormulaSet $ c)

delete :: Formula -> BasicClause -> BasicClause
delete = modifyFormulaSet . Set.delete

fromOrdList :: [Formula] -> BasicClause
fromOrdList = BasicClause . Set.fromAscList . filter isAcceptable

fromList :: [Formula] -> BasicClause
fromList = BasicClause . Set.fromList . filter isAcceptable

isAcceptable :: Formula -> Bool
isAcceptable = not . familyIs TrivFalse

modifyFormulaSet :: (Set Formula -> Set Formula) -> BasicClause -> BasicClause
modifyFormulaSet f = BasicClause . f . toFormulaSet

{- normalize: Given

  - a BasicClause cl

  If cl contains a tautology or two complementary
  formulas, a singleton clause with a tautology
  is returned. Furthermore, formulas of the form
  @_n<r>F_i (1 <= i <= k, F_i is not a nominal)
  are merged in a formula @_n<r>(F_1 v ... v F_k).
  This should avoid the generation of too many
  new nominals.

  Observe that, by construction, no BasicClause contain
  formulas of the form @n -n nor @n -True
-}
normalize :: BasicClause -> BasicClause
normalize cl
    | isTaut cl = singletonClause (at (inputNom 0) taut)
    | otherwise = mergeDiamonds cl

{- isTaut: Given

   - a BasicClause c

  returns True iff c contains complementary formulas, or a
  formula of the form @_n Taut
-}
isTaut :: BasicClause -> Bool
isTaut cl = (any (familyIs TrivTrue) theRest) || (any containsComp atNegLits)
            where (atNegLits, theRest) = partition (isAtNegLit . family) . Set.toList . toFormulaSet $ cl
                  containsComp f       = any (f `isComplementaryLiteralOf`) theRest

{- mergeDiamonds: Given

  - a BasicClause cl

  returns a clause where all the formulas in cl of the
  form @_n<r>F_i (1 <= i <= k, F_i is not a nominal) have been merged in a
  single formula of the form @_n<r>(F_1 v ... v F_k).
-}
mergeDiamonds :: BasicClause -> BasicClause
mergeDiamonds  = modifyFormulaSet (\s -> runIdentity $ do
                   (dias, theRest) <- return $ Set.partition (isAComplexDia . family) s
                   groupedFormulas <- return $ classifySetBy (criteria3 prefix (relation . removePrefix) family) dias
                   finalFormulas   <- return $ map mergeDiamonds' (Map.elems groupedFormulas)
                   return $ foldl' (flip Set.insert) theRest finalFormulas)

{- mergeDiamonds: Given

    - a list of formulas of the form [@i<r>f1, ..., @i<r>fn]

    returns the formula @i<r>(f1 v .... v fn)
-}
mergeDiamonds' :: [Formula] -> Formula
mergeDiamonds' fs = at i . diam $ foldl1' disj . map (removeModality . removePrefix) $ fs
    where i    = prefix . head $ fs
          diam = modality . removePrefix . head $ fs


-----------------------------------------------------
-- QuickCheck stuff
-----------------------------------------------------

newtype AtDiaForms = AtDiaForms (Nominal, Rel, Bool, [Formula]) deriving Show

forms      :: AtDiaForms -> [Formula]
formsAsDis :: AtDiaForms -> Formula
asFormula  :: AtDiaForms -> Formula
dia        :: AtDiaForms -> (Rel -> Formula -> Formula)
distrAtDia :: AtDiaForms -> [Formula]
prefNom    :: AtDiaForms -> Nominal

forms        (AtDiaForms (_, _, _, fs))    = fs
formsAsDis   (AtDiaForms (_, _, _, fs))    = foldl1 disj fs
asFormula  x@(AtDiaForms (i, r, _, fs))    = at i (dia x r (foldl1 disj fs))
dia          (AtDiaForms (_, _, isInv, _)) = if isInv then diamondInv else diamond
distrAtDia x@(AtDiaForms (i, r, _, fs))    = map (at i . dia x r) fs
prefNom      (AtDiaForms (i, _, _, _))     = i

instance Arbitrary AtDiaForms where
    arbitrary = do
                  n  <- arbitrary
                  r  <- arbitrary
                  b  <- arbitrary
                  fs <- arbitrary
                  let fs' = filter (isAComplexDia . family . at n . diamond r) fs
                  return $ AtDiaForms (n, r, b, fs')

    coarbitrary = undefined

prop_mergesOneDiamond :: AtDiaForms -> Bool
prop_mergesOneDiamond x = formsAsDis x == (removeModality . removePrefix $ f)
    where f           = mergeDiamonds' (distrAtDia x)

prop_mergesManyDiamonds :: [AtDiaForms] -> Bool
prop_mergesManyDiamonds xs =  (mergeDiamonds . fromList . concatMap distrAtDia $ xs') ==
                              (fromList . map asFormula $ xs')
    where xs' = nubBy (\a b -> prefNom a == prefNom b) (filter (not . null . forms) xs)

instance Arbitrary BasicClause where
    arbitrary   = liftM fromList atFormulaList
    coarbitrary = undefined