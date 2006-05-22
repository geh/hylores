----------------------------------------------------
--                                                --
-- SelClause.hs:                                  --
-- A SelClause is a FastClause with the           --
-- application of a SelectionFunction             --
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

module SelClause (
    -- types
    SelClause, SelFunc, IFormula,

    -- clause constructors
    fromSimpleClause, fromFastClause,

    -- SelFunc constructors
    selFunc,
    nil,         -- (fast) nil selection function
    firstMatch,  -- makes a selection function given some boolean criteria

    -- manipulators
    deleteDist, splitByDist,

    -- observers
    isEmpty, size, contains, distFormula, nothingSelected,
    selFormula,	maxFormula, maxFormula',

    -- other
    toSimpleClause, toFastClause, asIFormulaList, toOrdList -- fold
) where


{- Imported Own Types -}

import Formula (Formula)
import Fmap (FormRep, IFormula)
import SimpleClause (SimpleClause)

import FastClause (FastClause)
import qualified FastClause as FC(fromSimpleClause, toSimpleClause,
                                  delete, deleteMax, maxFormula, maxFormula',
                                  fold, asIFormulaList, toOrdList,
                                  isEmpty, size, contains)

{- Declared Types -}

data SelClause = SC (Maybe Formula) FastClause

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

instance Eq SelClause where
    (SC _ cl1) == (SC _ cl2) = cl1 == cl2

instance Ord SelClause where
    compare (SC _ cl1) (SC _ cl2) = compare cl1 cl2


instance Show SelClause where
    show cl = "[" ++ (commas  (map show' formulaList)) ++ "]"
        where formulaList   = fold (:) [] cl
              show' f       = (show f) ++ (decorate f)
              decorate f    = (maxDecor f) ++ (selDecor f)
              selDecor f    = if (Just f == selF) then "*" else ""
              maxDecor f    = if (f == maxF) then "+" else ""
              selF          = selFormula cl
              maxF          = maxFormula cl
              commas []     = []
              commas [x]    = x
              commas (x:xs) = x ++ ", " ++ (commas xs)


fromSimpleClause :: FormRep -> SelFunc -> SimpleClause -> SelClause
fromSimpleClause r s = (fromFastClause s) . (FC.fromSimpleClause r)

fromFastClause :: SelFunc -> FastClause -> SelClause
fromFastClause  N      c = SC Nothing c
fromFastClause (F s b) c = SC selectedFormula c
                    where selectedFormula = fst (FC.fold s (Nothing, b) c)

nil :: SelFunc
nil = N

selFunc :: (Formula->(Maybe Formula,a)->(Maybe Formula,a)) -> a -> SelFunc
selFunc s b = F s b

firstMatch :: (Formula -> Bool) -> SelFunc
firstMatch p = F sf ()
              where sf f (Nothing, x) = (pickOrNothing f, x)
                    sf _  r           = r
                    pickOrNothing f   = if (p f) then (Just f) else Nothing


deleteDist :: SelClause -> FastClause
deleteDist (SC Nothing  c) = FC.deleteMax c
deleteDist (SC (Just f) c) = FC.delete f c

isEmpty :: SelClause -> Bool
isEmpty (SC (Just _) _) = False
isEmpty (SC Nothing  c) = FC.isEmpty c

size :: SelClause -> Int
size (SC _ c) = FC.size c

contains :: SelClause -> Formula -> Bool
contains (SC (Just f') c) f = (f == f') || FC.contains c f
contains (SC Nothing   c) f = FC.contains c f

distFormula :: SelClause -> Formula
distFormula (SC (Just f)  _) = f
distFormula (SC Nothing   c) = FC.maxFormula c

splitByDist :: SelClause -> (Formula, SimpleClause)
splitByDist (SC (Just f) c) = (f, FC.toSimpleClause . FC.delete f $ c)
splitByDist (SC Nothing  c) = (FC.maxFormula c, FC.toSimpleClause . FC.deleteMax $ c)

nothingSelected :: SelClause -> Bool
nothingSelected (SC Nothing _) = True
nothingSelected  _             = False

selFormula :: SelClause -> Maybe Formula
selFormula (SC x _) = x

maxFormula  :: SelClause -> Formula
maxFormula' :: SelClause -> IFormula
maxFormula  (SC _ c) = FC.maxFormula c
maxFormula' (SC _ c) = FC.maxFormula' c

toSimpleClause :: SelClause -> SimpleClause
toSimpleClause = FC.toSimpleClause . toFastClause

toFastClause :: SelClause -> FastClause
toFastClause (SC _ c) = c

toOrdList :: SelClause -> [Formula]
toOrdList = FC.toOrdList . toFastClause

asIFormulaList :: SelClause -> [IFormula]
asIFormulaList = FC.asIFormulaList . toFastClause

fold  :: (Formula -> a -> a) -> a -> SelClause -> a
fold  g b (SC _ c) = FC.fold g b c
