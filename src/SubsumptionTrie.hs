module SubsumptionTrie(SubsumptionTrie, empty, add, subsumes,
                       prop_containedClausesAreSubsumed, prop_subsumesIffSubclause)

where

import Control.Monad(liftM, liftM2)
import Data.List(sort, nub)

import Test.QuickCheck(Arbitrary(..), Property, classify)

import Fmap(IFormula)
import FullClause(FullClause, toIFormulaList)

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

add :: FullClause -> SubsumptionTrie -> SubsumptionTrie
add = addSortedList . asSortedList

asSortedList :: FullClause -> [IFormula]
asSortedList = sort . toIFormulaList

addSortedList :: [IFormula] -> SubsumptionTrie -> SubsumptionTrie
addSortedList []       _   = Nil -- the empty clause subsumes all! (possible trie prunning)
addSortedList l        Nil = foldr (\i st -> Node i Nil Nil st) Nil l
addSortedList l@(x:xs) st  = case compare x (val st) of
                               EQ -> if isNil (next st)
                                       then st  -- subsumed by the current clause
                                       else st{next  = addSortedList xs (next  st)}
                               LT -> st{left  = addSortedList l  (left  st)}
                               GT -> st{right = addSortedList l  (right st)}

subsumes :: SubsumptionTrie -> FullClause -> Bool
subsumes st  = subsumesSL st . asSortedList

subsumesSL :: SubsumptionTrie -> [IFormula] -> Bool
subsumesSL Nil  _       = False     -- the empty set of clauses subsumes nothing
subsumesSL _    []      = False
subsumesSL st  l@(x:xs) = case compare x (val st) of
                            EQ -> isNil (next st)          || -- end of branch, subsumed! or
                                  subsumesSL (next  st) xs || -- subsumer contains x or
                                  subsumesSL (right st) xs    -- subsumer does not contains x
                                                              --
                            LT -> subsumesSL (nodeFor x $ left  st) l || -- subsumer contains x, or
                                  subsumesSL st xs                       -- subsumer does not contains x
                                                                         --
                            GT -> subsumesSL (right st) l -- nothing to do here, moving right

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
prop_subsumesIffSubclause ifls ifl = classify isSub "subsumed" $ isSub == (subsumesSL st (unIFL ifl))
    where xs    = map unIFL ifls
          st    = foldr addSortedList Nil xs
          isSub = any (`isSubListOrd` ifl) ifls

isSubListOrd :: IFormulaList -> IFormulaList -> Bool
isSubListOrd (IFL [])      _           = True
isSubListOrd (IFL _)      (IFL  [])    = False
isSubListOrd (IFL (x:xs)) (IFL (y:ys)) = case compare x y of
                                           EQ -> isSubListOrd (IFL xs) (IFL ys)
                                           LT -> False
                                           GT -> isSubListOrd (IFL (x:xs)) (IFL ys)