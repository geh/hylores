----------------------------------------------------
--                                                --
-- Fmap.hs:                                       --
-- Structure used for the Formula Repository.     --
-- A hash function that transform formulas to     --
-- integers.  We use negative numbers for         --
-- negations.                                     --
--                                                --
----------------------------------------------------

{-
Copyright (C) HyLoRes 2002-2006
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

module Fmap (
    -- types
    FormRep, IFormula,

    -- Lookup
     getIndex,

    -- insert
    insertInRep, insertInRepIdx,

    -- empty
    emptyFR,

    -- for debugging
    buildFromList,

    -- QuickCheck testcases
    prop_indexesDontChange, prop_negLiteralsAreNeg, prop_ZeroNotAllowedAsVal
)

where

import Data.Maybe(fromJust, fromMaybe)

import Data.Map(Map)
import qualified Data.Map as Map(empty, lookup, size)

import Control.Monad.State(State(..))

import Base(($.), insertLookup)

import FormulaFamily(isAtNegLit)
import Formula(Formula, neg, family)

import Test.QuickCheck(forAll, (==>))
import qualified Test.QuickCheck(Property)
import Formula(atFormula, atFormulaList)

{- Index to a Formula -}
type IFormula = Int

newtype FormRep = FormRep (Map Formula IFormula) deriving Show

emptyFR :: FormRep
emptyFR = FormRep Map.empty

insertInRepIdx :: FormRep -> Formula -> (IFormula, FormRep)
insertInRepIdx (FormRep m) f = (properVal, FormRep newMap)
    where (valInMap, newMap)   = insertLookup properF aNewVal m
          aNewVal              = Map.size m + 1  -- 0 is an illegal value, for 0 == (negate 0)
          val                  = fromMaybe aNewVal valInMap
          (properF, properVal) = if isAtNegLit . family $ f
                                   then (neg f, negate val)
                                   else (    f,        val)

insertInRep :: FormRep -> Formula -> FormRep
insertInRep = snd $. insertInRepIdx

lookupIndex :: FormRep -> Formula -> Maybe IFormula
lookupIndex (FormRep m) f
    | isAtNegLit . family $ f = do n <- Map.lookup (neg f) m
                                   return (negate n)
    | otherwise               = Map.lookup f m

getIndex :: FormRep -> Formula -> IFormula
getIndex = fromJust $. lookupIndex


-------------------------------------------------------------------------------
-- QuickCheck stuff
-------------------------------------------------------------------------------

buildFromList :: [Formula] -> ([IFormula], FormRep)
buildFromList xs = runState allInserts emptyFR
    where allInserts = mapM (State . flip insertInRepIdx) xs

prop_indexesDontChange :: Test.QuickCheck.Property
prop_indexesDontChange = forAll atFormulaList $ \fs -> testProp fs
    where testProp fs = map (getIndex afterManyInsertions) severalCopiesOfFs == indexes
              where (indexes, afterManyInsertions) = buildFromList severalCopiesOfFs
                    severalCopiesOfFs              = concat . take 5 $ repeat fs

prop_negLiteralsAreNeg :: Test.QuickCheck.Property
prop_negLiteralsAreNeg = forAll atFormula $ \f -> isLit f ==> testProp f
    where isLit    f = (isAtNegLit . family $ f) || (isAtNegLit . family . neg $ f)
          testProp f = (getIndex rep f) == (negate $ getIndex rep (neg f))
              where rep = (insertInRep emptyFR f)

prop_ZeroNotAllowedAsVal :: Test.QuickCheck.Property
prop_ZeroNotAllowedAsVal = forAll atFormulaList $ \fs -> all (/= 0) (iFormulasFor fs)
    where iFormulasFor = fst . buildFromList