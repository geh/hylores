{-# OPTIONS_GHC -fglasgow-exts #-}
----------------------------------------------------
--                                                --
-- HyLoRes.Clause.FullClause.hs:                  --
-- Clauses with access to maximum formula in      --
-- O(1), where the selection function was applied --
-- and with a clause identifier                   --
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

module HyLoRes.Clause.FullClause(FullClause, ClauseId, IFormula,
                                 makeFullClause,
                                 clauseId, toIFormulaList,
                                 selectedFormula, distFormula, splitByDist,
                                 --
                                 SelFunc,
                                 selFunc,
                                 nil,         -- (fast) nil selection function
                                 firstMatch,  -- makes a selection function given some boolean criteria)
)

where

import Test.QuickCheck(Arbitrary(..))

import Data.List(foldl')
import Data.Maybe(fromMaybe)

import HyLoRes.Util(compareUsing, showListWith)

import HyLoRes.Formula(Formula)
import HyLoRes.Clause(Clause(..))
import HyLoRes.Clause.BasicClause(BasicClause, delete)


import HyLoRes.Formula.Rep(IFormula, FormRep, getIndex, insertInRep, emptyFR)

data FullClause = FullClause {clauseId         :: ClauseId,
                              toBasicClause    :: BasicClause,
                              cachedMaxFormula :: Formula,
                              selectedFormula  :: Maybe Formula,
                              toIFormulaList   :: [IFormula]}

type ClauseId = Int

instance Eq FullClause where
    c1 == c2 = (toBasicClause c1) == (toBasicClause c2)

instance Ord FullClause where
    compare = compareUsing toBasicClause

instance Show FullClause where
    showsPrec _ cl = showChar 'C' . shows (clauseId cl) . showString ": " .
                     showListWith showF (showChar '{') (toAscFormulaList cl) (showChar '}')
        where showF    f = shows f . maxDecor f . selDecor f
              maxDecor f = if f == maxFormula cl then showChar '+' else id
              selDecor f = if (Just f) == selectedFormula cl then showChar '*' else id


instance Clause FullClause where
    isEmpty         = isEmpty . toBasicClause
    size            = size . toBasicClause

    contains        = contains . toBasicClause
    c `subset` c'   = (toBasicClause c) `subset` (toBasicClause c')
    c `subsetEq` c' = (toBasicClause c) `subsetEq` (toBasicClause c')

    maxFormula      = cachedMaxFormula

    toFormulaList    = toFormulaList . toBasicClause
    toAscFormulaList = toAscFormulaList . toBasicClause


makeFullClause :: FormRep -> SelFunc -> ClauseId -> BasicClause -> FullClause
makeFullClause fr sf clId cl = FullClause{clauseId         = clId,
                                          toBasicClause    = cl,
                                          cachedMaxFormula = maxFormula cl,
                                          selectedFormula  = selectFormula sf cl,
                                          toIFormulaList   = map (getIndex fr) (toFormulaList cl)}

selectFormula :: SelFunc -> BasicClause -> Maybe Formula
selectFormula  N      _  = Nothing
selectFormula (F s b) cl = fst $ foldl' (flip s) (Nothing, b) (toAscFormulaList cl)

distFormula :: FullClause -> Formula
distFormula cl = fromMaybe (maxFormula cl) (selectedFormula cl)

splitByDist :: FullClause -> (Formula, BasicClause)
splitByDist cl = (distF, delete distF . toBasicClause $ cl)
    where distF = distFormula cl

-----------------------------------------------
-- Selection functions
-----------------------------------------------

{-
 Formulas are selected using fold. Thus, as a SelFunc is a pair made of
 - the function that will be used to fold the clause. 'a' is the
   state or information that the selection function might need, while
   Maybe Formula is the (so far) selected formula, if any
 - the initial "state" needed by the selection function.

 N is a special selection function that selects nothing. We use it to avoid
 folding the clause when nothing will be selected anyway.
-}
data SelFunc = N
             | forall a . F (Formula -> (Maybe Formula, a) -> (Maybe Formula, a)) a

nil :: SelFunc
nil = N

selFunc :: (Formula -> (Maybe Formula, a) -> (Maybe Formula, a)) -> a -> SelFunc
selFunc s b = F s b

firstMatch :: (Formula -> Bool) -> SelFunc
firstMatch p = F sf ()
              where sf f (Nothing, x) = (pickOrNothing f, x)
                    sf _  r           = r
                    pickOrNothing f   = if (p f) then (Just f) else Nothing

-----------------------------------------------------
-- QuickCheck stuff
-----------------------------------------------------

instance Arbitrary FullClause where
    arbitrary = do aBasicClause <- arbitrary
                   clId         <- arbitrary
                   let fr       =  foldl' insertInRep emptyFR (toFormulaList aBasicClause)
                   return $ makeFullClause fr nil clId aBasicClause

    coarbitrary = undefined
