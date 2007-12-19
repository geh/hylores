----------------------------------------------------
--                                                --
-- HyLoRes.ClauseSet.Subsumption.SubsumptionTrie: --
-- Structure to check if new clauses are subsumed --
-- by the set of clauses                          --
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

module HyLoRes.ClauseSet.Subsumption.SubsumptionTrie(
    SubsumptionTrie, empty, add, subsumes,
    unit_tests)

where

import Control.Monad ( liftM, liftM2 )

import Data.List ( sort, nub )

import Test.QuickCheck ( Arbitrary(..), Property, classify )
import HyLo.Test       ( UnitTest, runTest )

import HyLoRes.Formula.Rep       ( IFormula )
import HyLoRes.Clause.FullClause ( FullClause, toIFormulaList )

data SubsumptionTrie = Nil
                     | Node{val   :: !IFormula,
                            left  :: !SubsumptionTrie,
                            right :: !SubsumptionTrie,
                            next  :: !SubsumptionTrie}

instance Show SubsumptionTrie where
    showsPrec _ Nil = showChar 'o'
    showsPrec _ st  = showParen True $ showChar 'N'     . showChar ' ' .
                                       shows (val st)   . showChar ' ' .
                                       shows (left  st) . showChar ' ' .
                                       shows (right st) . showChar ' ' .
                                       shows (next  st)

empty :: SubsumptionTrie
empty = Nil

add :: FullClause f -> SubsumptionTrie -> SubsumptionTrie
add = addSortedList . asSortedList

asSortedList :: FullClause f -> [IFormula]
asSortedList = sort . toIFormulaList

addSortedList :: [IFormula] -> SubsumptionTrie -> SubsumptionTrie
addSortedList []       _   = Nil -- the empty clause subsumes all!
                                 -- (possible trie prunning)
addSortedList l        Nil = foldr (\i st -> Node i Nil Nil st) Nil l
addSortedList l@(x:xs) st  = case compare x (val st) of
                               EQ -> if isNil (next st)
                                      then st  -- subsumed by current clause
                                      else st{next = addSortedList xs (next st)}
                               LT -> st{left  = addSortedList l  (left  st)}
                               GT -> st{right = addSortedList l  (right st)}

subsumes :: SubsumptionTrie -> FullClause f -> Bool
subsumes st  = subsumesSL st . asSortedList

subsumesSL :: SubsumptionTrie -> [IFormula] -> Bool
subsumesSL Nil  _       = False     -- the empty set of clauses subsumes nothing
subsumesSL _    []      = False
subsumesSL st  l@(x:xs) = case compare x (val st) of
                            EQ -> or [
                                   isNil (next st),
                                       -- end of branch, subsumed! or

                                    subsumesSL (next  st) xs,
                                       -- subsumer contains x or

                                    subsumesSL (right st) xs
                                       -- subsumer does not contains x
                                  ]
                            --
                            LT -> or [
                                    subsumesSL (nodeFor x $ left  st) l,
                                       -- subsumer contains x, or

                                    subsumesSL st xs
                                       -- subsumer does not contains x
                                  ]
                            --
                            GT -> subsumesSL (right st) l
                                       -- nothing to do here, moving right

isNil :: SubsumptionTrie -> Bool
isNil Nil = True
isNil _   = False

nodeFor :: IFormula -> SubsumptionTrie -> SubsumptionTrie
nodeFor _ Nil = Nil
nodeFor x st  = case compare x (val st) of
                  EQ -> st
                  LT -> left st
                  GT -> right st

-----------------------------------
-- QuickCheck stuff
-----------------------------------

newtype IFormulaList = IFL{unIFL :: [IFormula]} deriving(Read, Show)

instance Arbitrary IFormulaList where
    arbitrary   = liftM (IFL . nub . sort) nonEmptyList
        where nonEmptyList = liftM2 (:) arbitrary arbitrary
    coarbitrary = undefined

prop_containedClausesAreSubsumed :: [IFormulaList] -> Bool
prop_containedClausesAreSubsumed ifls = all (subsumesSL st) xs
    where xs = map unIFL ifls
          st = foldr addSortedList Nil xs

prop_subsumesIffSubclause :: [IFormulaList] -> IFormulaList -> Property
prop_subsumesIffSubclause ifls ifl = classify isSub "subsumed" $
                                         isSub == (subsumesSL st (unIFL ifl))
    where xs    = map unIFL ifls
          st    = foldr addSortedList Nil xs
          isSub = any (`isSubListOrd` ifl) ifls

isSubListOrd :: IFormulaList -> IFormulaList -> Bool
isSubListOrd (IFL [])      _           = True
isSubListOrd (IFL _)      (IFL  [])    = False
isSubListOrd (IFL (x:xs)) (IFL (y:ys)) =
    case compare x y of
      EQ -> isSubListOrd (IFL xs) (IFL ys)
      LT -> False
      GT -> isSubListOrd (IFL (x:xs)) (IFL ys)

unit_tests :: UnitTest
unit_tests = [
   ("contained clauses are subsumed", runTest prop_containedClausesAreSubsumed),
   ("subsumes iff subclause",         runTest prop_subsumesIffSubclause)
  ]
