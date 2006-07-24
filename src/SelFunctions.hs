----------------------------------------------------
--                                                --
-- SelFunctions.hs:                               --
-- Selection functions and selection functions    --
-- generators                                     --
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

module SelFunctions(
  firstMatch,

  makeClass, minInClass, minLevelInClass,

  SelFuncString, fromSelFuncString,

  sf1, sf2, sf3, sf4, sf5, sf6, sfnboad
) where

import Base (atLeastOne, compareUsing)
import FormulaFamily(FormulaFamily(..), isAtNegLit, isInLIT_P, isABox, isAComplexDia)
import Formula (Formula, family, familyIs,
                level, prefix)
import FullClause(SelFunc, selFunc)


type SelFuncString = String

{- Given:

  - a boolean function f

  returns a selection function that selects the first (i.e. the smaller)
  formula in the clauses that satisfies f
-}
firstMatch :: (Formula -> Bool) -> SelFunc
firstMatch p = selFunc sf ()
              where sf f (Nothing, x) = (pickOrNothing f, x)
                    sf _  r           = r
                    pickOrNothing f   = if (p f) then (Just f) else Nothing


{- Given:

  - a list of boolean functions l

  returns a function that returns true whenever any of the
  functions in l return true
-}
makeClass :: [ (Formula -> Bool) ] -> Formula -> Bool
makeClass l f = any ($ f) l

{- Given:

  - a list l of boolean functions

  returns a selection function such that, if it selects a formula f of
  a clause c, that means that, for some integer n:

  1. f is the smallest function that satisfies the n-th function of l
  2. no formula in c satisfies the m-th function of l, for m < n
-}
minInClass:: [ (Formula -> Bool) ] -> SelFunc
minInClass l = selFunc ((minInClass'. reverse . map (not .)) l) ()

minInClass' :: [ (Formula -> Bool) ] -> (Formula->(Maybe Formula, ())->(Maybe Formula, ()))
minInClass' l f st@(Nothing, ())
    | (not . isInLIT_P . family) f && (any ($ f) l) = (Just f, ())
    | otherwise                                     = st
minInClass' l f st@(Just f', ())
    | (not . isInLIT_P . family) f && (idx f' < idx f) = (Just f, ())
    | otherwise                                        = st
      where idx formula = (length . takeWhile ($ formula)) l


{- Given:

  - a list l of boolean functions

  returns a selection function such that, if it selects a formula f of
  a clause c, that means that, for some integer n:

  1. f is the smallest function in the lowest level (i.e. the level of the
     prefix is closest to 0) that satisfies the n-th function of l
  2. no formula in c satisfies the m-th function of l, for m < n
-}
minLevelInClass:: [ (Formula -> Bool) ] -> SelFunc
minLevelInClass l = selFunc ((minLevelInClass'. reverse . map (not .)) l) ()

minLevelInClass' :: [ (Formula -> Bool) ] -> (Formula->(Maybe Formula, ())->(Maybe Formula, ()))
minLevelInClass' l f st@(Nothing, ())
    | (not . isInLIT_P . family) f && (any ($ f) l) = (Just f, ())
    | otherwise                                     = st
minLevelInClass' l f st@(Just f', ())
    | (not . isInLIT_P . family) f &&
      (LT == idxCmp || (EQ == idxCmp && lowerLevel)) = (Just f, ())
    | otherwise                                      = st
      where idx formula = (length . takeWhile ($ formula)) l
            levelF      = (level . prefix)
            idxCmp      = (compareUsing idx) f' f
            lowerLevel  = levelF f < levelF f'


{- Given:
  - a string that describes how to build a selection function
    using minInClass or minLevelInClass

  returns an appropiate selection function.
-}
fromSelFuncString :: SelFuncString -> SelFunc
fromSelFuncString ('L':xs) = fromSelFuncString' minLevelInClass xs
fromSelFuncString  xs      = fromSelFuncString' minInClass xs

fromSelFuncString' :: ([ (Formula -> Bool) ] -> SelFunc) -> SelFuncString -> SelFunc
fromSelFuncString' f l = f (map c2f l)
    where c2f 'n' = isAtNegLit . family
          c2f 'a' = familyIs AtnConjF
          c2f 'o' = familyIs AtnDisjF
          c2f 'd' = isAComplexDia . family
          c2f 'b' = isABox . family
          c2f _   = error "Error in string specifying selection function.\n"

sf1, sf2, sf3, sf4, sf5, sf6, sfnboad :: SelFunc

{-
  Selects the first formula that is neither a positive
  literal nor of the form @_i<>A
-}
sf1 = firstMatch $ not . (atLeastOne isInLIT_P  isAComplexDia) . family


{-
  Selects the smallest formula (not in LIT-P) that belongs
  to one of the following (ordered) categories (the lower the
  category, the higher the priority):

  1. @_i -a | @_i (A v B) |  @_i (A ^ B)
  2. @_i <>A
  3. @_i []A
-}
sf2 = minInClass [makeClass [isAtNegLit . family, familyIs AtnDisjF, familyIs AtnConjF],
                  isAComplexDia . family, isABox . family]


{-
  Selects the smallest formula (not in LIT-P) that belongs
  to one of the following (ordered) categories (the lower the
  category, the higher the priority)

  1. @_i -a | @_i (A v B)
  2. @_i <>A
  3. @_i (A ^ B)
  4. @_i []A
-}
sf3 = minInClass [makeClass [isAtNegLit . family, familyIs AtnDisjF],
                  isAComplexDia . family, familyIs AtnConjF, isABox . family]


{-
  Selects the smallest formula (not in LIT-P) that belongs
  to one of the following (ordered) categories (the lower the
  category, the higher the priority)

  1. @_i (A v B)
  2. @_i <>A
  3. @_i -a
  4. @_i (A ^ B)
  5. @_i []A
-}
sf4 = minInClass [familyIs AtnDisjF, isAComplexDia . family, isAtNegLit . family, familyIs AtnConjF, isABox . family]


{-
  Selects the *closest* formula (not in LIT-P) that belongs
  to one of the following (ordered) categories (the lower the
  category, the higher the priority)

  1. @_i -a | @_i (A v B)
  2. @_i <>A
  3. @_i (A ^ B)
  4. @_i []A
-}
sf5 = minLevelInClass [makeClass [isAtNegLit . family, familyIs AtnDisjF],
                       isAComplexDia . family, familyIs AtnConjF, isABox . family]

sf6 = minLevelInClass [familyIs AtnDisjF, isAComplexDia . family, isAtNegLit . family, familyIs AtnConjF, isABox . family]

sfnboad = selFunc sfnboad' ()

sfnboad' :: Formula->(Maybe Formula, ())->(Maybe Formula, ())
sfnboad' f st@(Nothing, ())
    | (not . isInLIT_P . family) f = (Just f, ())
    | otherwise                    = st
sfnboad' f st@(Just f', ())
    | isAComplexDia . family $ f' = if (notLIT_P && notADia) then selectF else st
    | familyIs AtnConjF f'        = if (notLIT_P && notADia && notACon) then selectF else st
    | familyIs AtnDisjF f'        = if (notLIT_P && notADia && notACon && notADis) then selectF else st
    | isABox . family $ f'        = if (notLIT_P && notADia && notACon && notADis && notABox) then selectF else st
    | isAtNegLit . family $ f'    = if (notLIT_P && notADia && notACon && notADis && notABox && notANegLit) then selectF else st
    | otherwise     = st
      where notABox    = not . isABox . family $ f
            notADia    = not . isAComplexDia . family $ f
            notACon    = not . familyIs AtnConjF $ f
            notADis    = not . familyIs AtnDisjF $ f
            notANegLit = not . isAtNegLit . family $ f
            notLIT_P   = not . isInLIT_P .family $ f
            selectF  = (Just f, ())