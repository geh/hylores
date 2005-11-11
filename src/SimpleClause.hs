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
	add, delete, normalizeClause, union, filter,

	-- observers
	isEmpty, size, contains, any, subset, subsetEq,
	
	-- other
	fold, foldl,

        -- to Save to File
        showSave, renameNominalsClause
) where

import Prelude hiding(filter, any, foldl)

{- Imported Types from Edision -}

import Collection (toOrdList)
import qualified UnbalancedSet as US (Set, empty, single, insert, delete, union,
                                      filter, null, size, member, subset, subsetEq, 
                                      fold, foldl, partition, minElem)
import Data.Map as Map (Map)

{- Imported Own Types -}

import Base (commaSeparate, atLeastOne, both)
import Formula (Formula, at, inputNom, taut, isSelfNeg, isAtFalse,
                isTrue, isAtNeg, isComplementaryLiteralOf, 
                prefix, relation, removePrefix, isAtDia, at, diamond,
                disj, removeModality, renameNominalsFormula)

{- Declared Types -}

type SimpleClause = US.Set Formula

instance Show SimpleClause where
    show cl = "[" ++ (commaSeparate (fold (:) [] cl)) ++ "]"

instance Ord SimpleClause where
    compare cl1 cl2 = compare (toOrdList cl1) (toOrdList cl2)

showSave :: SimpleClause -> String
showSave cl = "(" ++ (ors  (map show formulaList)) ++ ")"
        where formulaList   = fold (:) [] cl
              ors []     = []
              ors [x]    = x
              ors (x:xs) = x ++ " | " ++ (ors xs)

renameNominalsClause :: Int -> Map.Map Formula Int -> SimpleClause -> 
			(Int, Map.Map Formula Int, SimpleClause)
renameNominalsClause n f cl = 
    fold (\frm -> \ (nb,fb,cl') -> 
	let (n', f', frm') = renameNominalsFormula nb fb frm
	    in (n', f', add frm' cl') ) 
     (n, f, US.empty) 
     cl

emptyClause :: SimpleClause
emptyClause = US.empty

singletonClause :: Formula -> SimpleClause
singletonClause = US.single

add :: Formula -> SimpleClause -> SimpleClause
add = US.insert

delete :: Formula -> SimpleClause -> SimpleClause
delete = US.delete 

union :: SimpleClause -> SimpleClause -> SimpleClause
union = US.union

filter :: (Formula -> Bool) -> SimpleClause -> SimpleClause
filter = US.filter

isEmpty :: SimpleClause -> Bool
isEmpty = US.null

size :: SimpleClause -> Int
size = US.size

contains :: SimpleClause -> Formula -> Bool
contains = US.member

any :: (Formula -> Bool) -> SimpleClause -> Bool
any p cl = fold (\f -> \b -> (b || p f)) False cl


subset, subsetEq :: SimpleClause -> SimpleClause -> Bool
subset   = US.subset
subsetEq = US.subsetEq


fold :: (Formula -> a -> a) -> a -> SimpleClause -> a
fold = US.fold


foldl :: (a -> Formula -> a) -> a -> SimpleClause -> a
foldl = US.foldl


{- normalizeClause: Given

  - a SimpleClause cl

  deletes from cl formulas of the form @_n -n, 
  and of the form (@n -T). Removes all formulas
  if cl contains a tautology or two complementary
  formulas.
-}
normalizeClause :: SimpleClause -> SimpleClause
normalizeClause cl 
    | isTaut cl = singletonClause (at (inputNom 0) taut)
    | otherwise = mergeDiamonds clNoFalseFormula
    where clNoFalseFormula = filter (not . (atLeastOne isSelfNeg isAtFalse)) cl


{- isTaut: Given 

   - a SimpleClause c

  returns True iff c contains complementary formulas, or a
  formula of the form @_n Taut
-}
isTaut :: SimpleClause -> Bool
isTaut cl = (any isTrue posFrs) || (any containsComp negFrs)
            where (negFrs, posFrs)  = US.partition isAtNeg cl
                  containsComp f    = any (f `isComplementaryLiteralOf`) posFrs

{- mergeDiamonds: Given

  - a SimpleClause cl
  
  returns a clause where all the formulas in cl of the 
  form @_n<r>F_i (1 <= i <= n) have been merged in a single formula of 
  the form @_n<r>(F_1 v ... v F_n)
-}
mergeDiamonds :: SimpleClause -> SimpleClause
mergeDiamonds cl = fold mergeDiaAdd emptyClause cl
    
mergeDiaAdd f cl
    | isAtDia f && diaInClause = add f' clNoDia
    | otherwise                = add f cl
    where n                = prefix f
          r                = (relation . removePrefix) f
          (clDia, clNoDia) = US.partition (both isAtDia matchingDiamond) cl
          diaInClause      = (not . isEmpty) clDia
          b                = US.minElem clDia
          f'               = at n (diamond r (disj (removeDia f) (removeDia b)))
          removeDia        = removeModality . removePrefix
          matchingDiamond  = both ((n==).prefix) ((r==).(relation.removePrefix))
