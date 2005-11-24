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

module Fmap (
    -- types
    FormRep, IFormula,

    -- Lookup
    getFormula, getIndex,

    -- insert
    insertInRep, insertInRepIdx,

    -- empty
    emptyFR
)

where

import FiniteMap

import FormulaFamily(isAtNegLit)
import Formula(Formula, neg, family)


type FormLookupTable = FiniteMap IFormula Formula
type KeyLookupTable = FiniteMap  Formula IFormula


{- Index to a Formula -}
type IFormula = Int

type FormRep = (FormLookupTable, KeyLookupTable)

insertInRepIdx :: FormRep -> Formula -> (FormRep, IFormula)
insertInRepIdx fr@(flt, klt) f =
       case (safegetIndex fr f) of {
         Nothing -> let {
                      k        = (sizeFM flt) + 1;
                      newFlt   = addToFM flt k f';
                      newKlt   = addToFM klt f' k;
                      (f', k') = if (isAtNegLit . family $ f)
                                     then ((neg f), -k)
                                     else (f, k)
                    } in
                    ((newFlt, newKlt), k');
        Just key -> (fr, key)
       }

insertInRep :: FormRep -> Formula -> FormRep
insertInRep fr f = fr'
                  where (fr', _) = insertInRepIdx fr f

emptyFR :: FormRep
emptyFR = (emptyFM, emptyFM)



safegetFormula :: FormRep -> IFormula -> Maybe Formula
safegetFormula (flt, _) key = case (lookupFM flt (abs key)) of {
                                 jf@(Just f) -> if (key > 0) then jf else Just (neg f);
                                     Nothing -> Nothing
                               }

getFormula :: FormRep -> IFormula -> Formula
getFormula fr key = f
                   where (Just f) = safegetFormula fr key

safegetIndex :: FormRep -> Formula -> Maybe IFormula
safegetIndex (_, klt) f
    | isAtNegLit . family $ f = case lookupFM klt (neg f) of
                                    Just n  -> Just $ -n
                                    Nothing -> Nothing
    | otherwise               = lookupFM klt f

getIndex :: FormRep -> Formula -> IFormula
getIndex fr f = n
               where (Just n) = safegetIndex fr f
