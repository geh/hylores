----------------------------------------------------
--                                                --
-- FastClause.hs:                                 --
-- A clause designed for the LR calculus. Holds   --
-- formulas in both flavours (literal and hashed) --
-- and can return the maximal formula of the      --
-- clause (using admOrdCmp) in o(1)               --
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

module FastClause (
    -- types
    FastClause,

    -- constructors
    emptyClause, add, add', fromSimpleClause,

    -- manipulators
    deleteMax, delete, union, filter, filter',

    -- observers
    isEmpty, size, contains, maxFormula, maxFormula', any,

    -- other
    toSimpleClause, fold, foldI
) where


import Prelude hiding(any, filter)

{- Imported Types from Edision -}

import Collection(toOrdList)
import qualified UnbalancedSet as US
import qualified MinHeap as MH

{- Imported Own Types -}
import Base(compareUsing)

import Formula(Formula, admOrdCmp)
import Fmap(IFormula, FormRep, getIndex, getFormula)

import SimpleClause(SimpleClause)
import qualified SimpleClause as SC hiding (SimpleClause)

{- Declared Types -}
data DecoratedFormula = DF{formula  :: Formula,
                           iformula ::  IFormula}

type FastClause = MH.Min US.Set DecoratedFormula

{-
 We want formulas inside the clause to be sorted using admOrdCmp and
 also want to get the maximal formula in o(1). On the other hand, the
 MinHeap structure can give us the *minimum* DecoratedFormula in o(1).
 So we order DecoratedFormulas using admOrdCmp but in reverse order.

 NOTE: delete and contains are using the fact that the IFormula is
       ignored during the computation of the order of DecoratedFormulas!
 NOTE': ordering for FastClause assumes the ordering of decorated
        formulas is the inversed admOrdCmp of the formula
-}
instance Eq DecoratedFormula where
  (==)  f1 f2 =  (formula f1) == (formula f2)

instance Ord DecoratedFormula where
  compare f1 f2 = admOrdCmp (formula f2) (formula f1)

{-
 The ordering for FastClause is based on the order of DecoratedFormula,
 but, we have to "invert" it to compensate the min-max issue (see above)
-}
instance Ord FastClause where
  compare = flip (compareUsing toOrdList)

emptyClause :: FastClause
emptyClause = MH.empty

decoratedFormula :: Formula -> IFormula -> DecoratedFormula
decoratedFormula f i = DF{formula = f, iformula = i}

add  :: FormRep -> Formula -> FastClause -> FastClause
add' :: FormRep -> IFormula -> FastClause -> FastClause
add  fr f = MH.insert $ decoratedFormula f (getIndex fr f)
add' fr i = MH.insert $ decoratedFormula (getFormula fr i) i

fromSimpleClause :: FormRep -> SimpleClause -> FastClause
fromSimpleClause fr = SC.fold (add fr) emptyClause


deleteMax :: FastClause -> FastClause
deleteMax = MH.deleteMin

-- delete' is not provided to encourage the use of delete
delete  :: Formula -> FastClause -> FastClause
delete  f = MH.delete $ decoratedFormula f 0   -- only f is used to compute the ordering!

union :: FastClause -> FastClause -> FastClause
union = MH.union

filter  :: (Formula -> Bool) -> FastClause -> FastClause
filter' :: (IFormula -> Bool) -> FastClause -> FastClause
filter  g = MH.filter (g . formula)
filter' g = MH.filter (g . iformula)


isEmpty :: FastClause -> Bool
isEmpty = MH.null

size :: FastClause -> Int
size = MH.size

contains :: FastClause -> Formula -> Bool
contains fc f = MH.member fc $ decoratedFormula f 0  -- only f is used to compute the ordering!

maxFormula  :: FastClause -> Formula
maxFormula' :: FastClause -> IFormula
maxFormula  = formula . MH.minElem
maxFormula' = iformula . MH.minElem

any :: (Formula -> Bool) -> FastClause -> Bool
any p cl = fold (\f -> \b -> (b || p f)) False cl


toSimpleClause :: FastClause -> SimpleClause
toSimpleClause = fold (SC.add) SC.emptyClause

fold  :: (Formula -> a -> a) -> a -> FastClause -> a
foldI :: (IFormula -> a -> a) -> a -> FastClause -> a
fold  g = MH.fold (g . formula)
foldI g = MH.fold (g . iformula)