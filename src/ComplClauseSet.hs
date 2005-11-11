----------------------------------------------------
--                                                --
-- ComplClauseSet.hs:                             --
-- A set of TaggedClauses ordered by complexity.  --
-- They can also be retrieved by age              --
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

module ComplClauseSet (
        -- types
        ComplClauseSet, ClauseId, TaggedClause, ComplexityParamStr, Maybe2(..),

	-- constructors
	newSet,
	
	-- manipulators
	add, minView, oldView,
	
	-- observers
	isEmpty, size, minElem,

) where

{- Imported Types from Edision -}

import EdisonPrelude(Maybe2(..))

import UnbalancedSet (Set)

import MinHeap (Min)
import qualified MinHeap as MH hiding (Min, Maybe2(..))


{- Imported Own Types -}
import Base(both, commaSeparateHdr)
import Formula

import SelClause(SelClause)
import qualified SelClause as C hiding (SelClause)

{- Declared Types -}

type ClauseComplexity = [Int]
type ComplexityParamStr = String

type ClauseId = Int
type TaggedClause = (ClauseId, SelClause)

type ComplClause = (ClauseComplexity, TaggedClause)

type ComplClauseSet = (Min Set ComplClause, ComplexityParamStr)

instance Ord TaggedClause where
    compare (id1, cl1) (id2, cl2) = if ( idCmp == EQ ) 
                                       then compare cl1 cl2
                                       else idCmp
                                        where idCmp = compare id1 id2

{-
  ComplClauses are ordered first by complexity; this way the minimum
  clause in the set will be the one with the least complexity. If
  two ComplClauses have the same complexity, we use the TaggedClause
  (note the tagged clause uses the ClauseId as the first criteria, which
  is faster than using SelClauses).
-}
instance Ord ComplClause where
    compare (str1, tc1) (str2, tc2) = if (complexityCmp == EQ)
                                         then (compare tc1 tc2)
                                         else complexityCmp
                                          where complexityCmp = (compare str1 str2)


instance Show ComplClauseSet where
    show  (set, _) = (commaSeparateHdr "Clauses: { " ordCompClauseList) ++ " }"
        where ordCompClauseList    = MH.toOrdSeq set


newSet :: ComplexityParamStr -> ComplClauseSet
newSet p = (MH.empty, p)

add :: TaggedClause -> ComplClauseSet -> ComplClauseSet
add tc@(_, cl) (s, p) = (MH.insert complClause s, p)
                  where complClause = (complexity p cl, tc)


minView :: ComplClauseSet -> Maybe2 TaggedClause ComplClauseSet
minView (s,p) = buildPair (MH.minView s)
            where buildPair Nothing2      = Nothing2
                  buildPair (Just2 (_,tc) s') = Just2 tc (s',p)

oldView :: ComplClauseSet -> Maybe2 TaggedClause ComplClauseSet
oldView (s,p) = if (MH.null s) 
                  then Nothing2 
                  else (Just2 oldest' oldestRemoved)
    where oldest                              = MH.fold1 older s
          (_, oldest')                        = oldest
          oldestRemoved                       = (MH.delete oldest s,p)
          older c1@(_,(id1,_)) c2@(_,(id2,_)) = if (id1 < id2) then c1 else c2

minElem :: ComplClauseSet -> TaggedClause
minElem = snd . MH.minElem . fst

isEmpty :: ComplClauseSet -> Bool
isEmpty = MH.null . fst

size :: ComplClauseSet -> Int
size = MH.size . fst


{------------------------------------------------------------}
{- Complexity calculation                                   -}
{------------------------------------------------------------}

{- complexity: Given

 - a ComplexityParamStr p, i.e. a String formed of 's', 'v', 'V',
   'd', 'D', 'l', 'L', 'M', 'B'; the clause will be priorized according 
   to this key:
   
   + 's' means the size of the clause, 
   + 'v' means the sum of the number of [not necessarily distinct] atoms 
     in the formulas of the clause, 
   + 'V' means the number of [not necessarily distinct] atoms in 
         the distinguished formula
   + 'd' means the maximum modalDepth of a formula, 
   + 'D' means the modalDepth of the distinguished formula, 
   + 'l' means the minimum level of the prefix of a formula in the clause
   + 'L' means the level of the prefix of the distinguished formula (the
      smaller the level, the bigger the priority)
   + 'M' means '1' if the distinguished formula is of the form @_n<>A and
      A is not a nominal, or '0' otherwise
   + 'B' means '1' if the distinguished formula is of the form @_n[]A, or
      '0' otherwise
      
 - a SelClause c

  returns the ClauseComplexity of c parameterized by p.
-}
complexity :: ComplexityParamStr -> SelClause -> ClauseComplexity
complexity p c = map c2v p
           where c2v 's' = C.size c
                 c2v 'v' = C.fold ((+) . countAtoms) 0 c
                 c2v 'V' = countAtoms distF
                 c2v 'd' = C.fold (max . formulaDepth) 0 c
                 c2v 'D' = formulaDepth  distF
                 c2v 'l' = C.fold (max . level . prefix) 0 c
                 c2v 'L' = (level . prefix) distF
                 c2v 'M' = if ((both isAtDia (not . isRel))  distF) 
                               then 1
                               else 0
                 c2v 'B' = if ( isAtBox distF )
                                then 1
                                else 0
                 c2v _   = error "Error in string specifying order for selection of given clause\n." 
                 distF   = C.distFormula c

                           
