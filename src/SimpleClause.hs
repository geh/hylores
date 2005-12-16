----------------------------------------------------
--                                                --
-- SimpleClause.hs:                               --
-- A clause formed of formulas with no            --
-- additional information nor optimized           --
-- operations                                     --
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

module SimpleClause (
    -- types
    SimpleClause,

    -- constructors
    emptyClause, singletonClause,

    -- manipulators
    add, delete, normalizeClause, union, filter, partition,

    -- observers
    isEmpty, size, contains, any, subset, subsetEq,

    -- other
    fold, foldl,

    -- to Save to File
    showSave, renameNominalsClause
) where

import Prelude hiding(filter, any, foldl)

{- Imported Types from Edision -}

import qualified Collection as C (toOrdList)
import qualified UnbalancedSet as US (Set, empty, single, insert, delete, union,
                                      filter, null, size, member, subset, subsetEq,
                                      fold, foldl, partition, minElem)
import Data.Map(Map)

{- Imported Own Types -}

import Base (commaSeparate, atLeastOne, both)
import FormulaFamily(FormulaFamily(..), isAtNegLit, isAComplexDia)
import Formula (Formula, inputNom, at, diamondInv, disj, taut,
                family, familyIs,
                isComplementaryLiteralOf,
                prefix, removePrefix, relation, removeModality, modality,
                renameNominalsFormula)

{- Declared Types -}

newtype SimpleClause = SC{asFormulaSet :: US.Set Formula} deriving(Eq)

instance Show SimpleClause where
    show cl = "[" ++ (commaSeparate (fold (:) [] cl)) ++ "]"

instance Ord SimpleClause where
    compare cl1 cl2 = compare (toOrdList cl1) (toOrdList cl2)
        where toOrdList = C.toOrdList . asFormulaSet

showSave :: SimpleClause -> String
showSave cl = "(" ++ (ors  (map show formulaList)) ++ ")"
        where formulaList   = fold (:) [] cl
              ors []     = []
              ors [x]    = x
              ors (x:xs) = x ++ " | " ++ (ors xs)

renameNominalsClause :: Int -> Map Formula Int -> SimpleClause ->  (Int, Map Formula Int, SimpleClause)
renameNominalsClause n f cl =
    fold (\frm -> \ (nb,fb,cl') ->
          let (n', f', frm') = renameNominalsFormula nb fb frm
          in (n', f', add frm' cl')
         )
         (n, f, emptyClause)
         cl

modifyFormulaSet :: (US.Set Formula -> US.Set Formula) -> SimpleClause -> SimpleClause
modifyFormulaSet f = SC . f . asFormulaSet

emptyClause :: SimpleClause
emptyClause = SC US.empty

{- Creates a singleton clause only if the formula is not trivially false
   (the empty clause is generated, otherwise) -}
singletonClause :: Formula -> SimpleClause
singletonClause f = if family f == TrivFalse
                        then emptyClause
                        else SC . US.single $ f

{- Adds a formula to the clause, only if is not trivially false -}
add :: Formula -> SimpleClause -> SimpleClause
add f = if family f == TrivFalse then id else modifyFormulaSet (US.insert f)

delete :: Formula -> SimpleClause -> SimpleClause
delete f = modifyFormulaSet (US.delete f)

union :: SimpleClause -> SimpleClause -> SimpleClause
union c = modifyFormulaSet (US.union . asFormulaSet $ c)

filter :: (Formula -> Bool) -> SimpleClause -> SimpleClause
filter f = modifyFormulaSet (US.filter f)

isEmpty :: SimpleClause -> Bool
isEmpty = US.null . asFormulaSet

size :: SimpleClause -> Int
size = US.size . asFormulaSet

contains :: SimpleClause -> Formula -> Bool
contains = US.member . asFormulaSet

any :: (Formula -> Bool) -> SimpleClause -> Bool
any p cl = fold (\f -> \b -> (b || p f)) False cl

partition :: (Formula -> Bool) -> SimpleClause -> (SimpleClause, SimpleClause)
partition f c = (SC neg, SC pos)
    where (neg, pos) = US.partition f . asFormulaSet $ c

subset, subsetEq :: SimpleClause -> SimpleClause -> Bool
subset   c c' = US.subset (asFormulaSet c) (asFormulaSet c')
subsetEq c c' = US.subsetEq (asFormulaSet c) (asFormulaSet c')


fold :: (Formula -> a -> a) -> a -> SimpleClause -> a
fold f x = US.fold f x . asFormulaSet

foldl :: (a -> Formula -> a) -> a -> SimpleClause -> a
foldl f x = US.foldl f x . asFormulaSet


{- normalizeClause: Given

  - a SimpleClause cl

  If cl contains a tautology or two complementary
  formulas, a singleton clause with a tautology
  is returned. Furthermore, formulas of the form
  @_n<r>F_i (1 <= i <= k, F_i is not a nominal)
  are merged in a formula @_n<r>(F_1 v ... v F_k).
  This should avoid the generation of too many
  new nominals.

  Observe that, by construction, no SimpleClause contain
  formulas of the form @n -n nor @n -True
-}
normalizeClause :: SimpleClause -> SimpleClause
normalizeClause cl
    | isTaut cl = singletonClause (at (inputNom 0) taut)
    | otherwise = mergeDiamonds cl


{- isTaut: Given

   - a SimpleClause c

  returns True iff c contains complementary formulas, or a
  formula of the form @_n Taut
-}
isTaut :: SimpleClause -> Bool
isTaut cl = (any (familyIs TrivTrue) theRest) || (any containsComp atNegLits)
            where (atNegLits, theRest)  = partition (isAtNegLit . family) cl
                  containsComp f    = any (f `isComplementaryLiteralOf`) theRest

{- mergeDiamonds: Given

  - a SimpleClause cl

  returns a clause where all the formulas in cl of the
  form @_n<r>F_i (1 <= i <= k, F_i is not a nominal) have been merged in a
  single formula of the form @_n<r>(F_1 v ... v F_k).
-}
mergeDiamonds :: SimpleClause -> SimpleClause
mergeDiamonds cl = fold mergeDiaAdd emptyClause cl

mergeDiaAdd :: Formula -> SimpleClause -> SimpleClause
mergeDiaAdd f cl
    | (isAComplexDia . family $ f) && diaInClause = add f' clNoDia
    | otherwise                                   = add f cl
    where n                = prefix f
          r                = (relation . removePrefix) f
          (clDia, clNoDia) = partition (both ((family f ==) . family) matchingDiamond) cl
          diaInClause      = (not . isEmpty) clDia
          b                = US.minElem . asFormulaSet $ clDia
          f'               = at n $ (modality . removePrefix $ f) (disj (removeDia f) (removeDia b))
          removeDia        = removeModality . removePrefix
          matchingDiamond  = both ((n ==) . prefix) ((r ==) . (relation . removePrefix))