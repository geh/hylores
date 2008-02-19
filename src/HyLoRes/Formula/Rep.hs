{-# OPTIONS_GHC -fglasgow-exts #-}
----------------------------------------------------
--                                                --
-- HyLoRes.Formula.Rep:                           --
-- Structure used for the Formula Repository.     --
-- A hash function that transform formulas to     --
-- integers.  We use negative numbers for         --
-- negations.                                     --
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

module HyLoRes.Formula.Rep (
    -- types
    FormRep, IFormula,

    -- Lookup
     getIndex,

    -- insert
    insert, insertIdx,

    -- empty
    empty,

    -- for debugging
    buildFromList,

    -- unit tests
    unit_tests
)

where

import Data.Maybe ( fromMaybe )

import Data.Map ( Map )
import qualified Data.Map as Map

import Control.Monad.State ( State(..), liftM )

import Test.QuickCheck ( Arbitrary )
import HyLo.Test       ( UnitTest, runTest )

import HyLoRes.Util ( ($.), insertLookup )

import HyLoRes.Formula      ( AtFormula, Formula, At, Nom, Prop, Neg,
                              neg, asAtOpaque )
import HyLoRes.Formula.Util ( isAtNegLit )


{- Index to a Formula -}
newtype IFormula = IF Int deriving (Eq, Ord, Show, Read, Num, Enum, Arbitrary )

newtype FormRep = FormRep (Map AtFormula IFormula) deriving Show

empty :: FormRep
empty = FormRep Map.empty

insertIdx :: FormRep -> AtFormula -> (IFormula, FormRep)
insertIdx (FormRep m) f = (properVal, FormRep newMap)
    where (valInMap, newMap)   = insertLookup properF aNewVal m
          aNewVal              = IF $ Map.size m + 1  -- 0 is an illegal value,
                                                      -- for 0 == (negate 0)
          val                  = fromMaybe aNewVal valInMap
          (properF, properVal) = if isAtNegLit f
                                   then (neg f, negate val)
                                   else (    f,        val)

insert :: FormRep -> AtFormula -> FormRep
insert = snd $. insertIdx

lookupIndex :: FormRep -> AtFormula -> Maybe IFormula
lookupIndex (FormRep m) f
    | isAtNegLit f = negate `liftM` Map.lookup (neg f) m
    | otherwise    = Map.lookup f m

getIndex :: FormRep -> AtFormula -> IFormula
getIndex = fromMaybe err_msg $. lookupIndex
    where err_msg = error "HyLoRes.Formula.Rep.getIndex: not found"


-------------------------------------------------------------------------------
-- QuickCheck stuff
-------------------------------------------------------------------------------

buildFromList :: [AtFormula] -> ([IFormula], FormRep)
buildFromList xs = runState allInserts empty
    where allInserts = mapM (State . flip insertIdx) xs

prop_indexesDontChange :: [AtFormula] -> Bool
prop_indexesDontChange fs = map i severalCopiesOfFs == indexes
    where severalCopiesOfFs              = concat . take 5 $ repeat fs
          (indexes, afterManyInsertions) = buildFromList severalCopiesOfFs
          i                              = getIndex afterManyInsertions


prop_negPropsAreNeg :: Formula (At Nom (Neg Prop)) -> Bool
prop_negPropsAreNeg f =  idx_f < 0 && idx_neg_f == negate idx_f
    where rep       = insert empty (asAtOpaque f)
          idx_f     = getIndex rep (asAtOpaque f)
          idx_neg_f = getIndex rep (asAtOpaque $ neg f)

prop_negNomsAreNeg :: Formula (At Nom (Neg Nom)) -> Bool
prop_negNomsAreNeg f =  idx_f < 0 && idx_neg_f == negate idx_f
    where rep       = insert empty (asAtOpaque f)
          idx_f     = getIndex rep (asAtOpaque f)
          idx_neg_f = getIndex rep (asAtOpaque $ neg f)


prop_zeroNotAllowedAsVal :: [AtFormula] -> Bool
prop_zeroNotAllowedAsVal fs = all (/= 0) (iFormulasFor fs)
    where iFormulasFor = fst . buildFromList

unit_tests :: UnitTest
unit_tests = [
    ("indexes don't change", runTest prop_indexesDontChange),
    ("neg props are neg",    runTest prop_negPropsAreNeg),
    ("neg noms are neg",     runTest prop_negNomsAreNeg),
    ("zero not allowed",     runTest prop_zeroNotAllowedAsVal)
  ]
