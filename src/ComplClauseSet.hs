----------------------------------------------------
--                                                --
-- ComplClauseSet.hs:                             --
-- A set of FullClauses ordered by complexity.    --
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
    ComplClauseSet, ComplexityParamStr, Maybe2(..),

    -- constructors
    newSet,

    -- manipulators
    add, removeById, minView, oldView,

    -- observers
    isEmpty, size, minElem,

) where

import Data.List(foldl')

{- Imported Types from Edison -}

import EdisonPrelude(Maybe2(..))

import UnbalancedSet (Set)

import MinHeap (Min)
import qualified MinHeap as MH hiding (Min, Maybe2(..))


{- Imported Own Types -}
import Base(commaSeparateHdr, compareUsing)
import FormulaFamily(isABox, isAComplexDia)
import Formula(family, countAtoms, formulaDepth, level, prefix)


import qualified Clause as C(Clause(..))
import FullClause(FullClause, ClauseId, clauseId, distFormula)

{- Declared Types -}

type ClauseComplexity = [Int]
type ComplexityParamStr = String


data ComplClause = CC{complexity   :: ClauseComplexity,
                      toFullClause :: FullClause} deriving(Eq)

data ComplClauseSet = CCS{clauseSet     :: Min Set ComplClause,
                          complexityStr :: ComplexityParamStr}

{-
  ComplClauses are ordered first by complexity; this way the minimum
  clause in the set will be the one with the least complexity. If
  two ComplClauses have the same complexity, we use the id
  (thus, this is a partial order!).
-}
instance Ord ComplClause where
    compare c1 c2 = if complexityCmp == EQ
                    then compareUsing (clauseId . toFullClause) c1 c2
                    else complexityCmp
                        where complexityCmp = (compareUsing complexity) c1 c2


instance Show ComplClause where
    show c = show (complexity c, toFullClause c)

instance Show ComplClauseSet where
    show  ccs = (commaSeparateHdr "Clauses: { " (asOrdCompClauseList ccs)) ++ " }"
        where asOrdCompClauseList    = MH.toOrdSeq . clauseSet


newSet :: ComplexityParamStr -> ComplClauseSet
newSet p = CCS{clauseSet     = MH.empty,
               complexityStr = p}

add :: FullClause -> ComplClauseSet -> ComplClauseSet
add cl ccs = ccs{clauseSet = MH.insert complClause (clauseSet ccs)}
        where complClause = CC{toFullClause = cl,
                               complexity   = buildComplexity (complexityStr ccs) cl}


minView :: ComplClauseSet -> Maybe (FullClause, ComplClauseSet)
minView ccs = buildPair . MH.minView . clauseSet $ ccs
            where buildPair Nothing2          = Nothing
                  buildPair (Just2 tc newSet) = Just (toFullClause tc, ccs{clauseSet = newSet})

oldView :: ComplClauseSet -> Maybe (FullClause, ComplClauseSet)
oldView ccs = if MH.null ccsAsSet
                  then Nothing
                  else Just (oldest', oldestRemoved)
    where ccsAsSet       = clauseSet ccs
          oldest         = MH.fold1 older ccsAsSet
          oldest'        = toFullClause oldest
          oldestRemoved  = ccs{clauseSet = MH.delete oldest ccsAsSet}
          older c1 c2    = if clId c1 < clId c2 then c1 else c2
          clId           = clauseId . toFullClause

removeById :: ClauseId -> ComplClauseSet -> ComplClauseSet
removeById clId ccs = ccs{clauseSet = MH.filter ((clId /=) . clauseId . toFullClause) ccsAsSet}
    where ccsAsSet       = clauseSet ccs

minElem :: ComplClauseSet -> FullClause
minElem = toFullClause . MH.minElem . clauseSet

isEmpty :: ComplClauseSet -> Bool
isEmpty = MH.null . clauseSet

size :: ComplClauseSet -> Int
size = MH.size . clauseSet


{------------------------------------------------------------}
{- Complexity calculation                                   -}
{------------------------------------------------------------}

{- buildComplexity: Given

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

 - a FullClause c

  returns the ClauseComplexity of c parameterized by p.
-}
buildComplexity :: ComplexityParamStr -> FullClause -> ClauseComplexity
buildComplexity p c = map c2v p
           where c2v 's' = C.size c
                 c2v 'v' = foldl' (flip $ (+) . countAtoms) 0 (C.toFormulaList c)
                 c2v 'V' = countAtoms distF
                 c2v 'd' = foldl' (flip $ max . formulaDepth) 0 (C.toFormulaList c)
                 c2v 'D' = formulaDepth  distF
                 c2v 'l' = foldl' (flip $ max . level . prefix) 0 (C.toFormulaList c)
                 c2v 'L' = (level . prefix) distF
                 c2v 'M' = if (isAComplexDia . family $ distF)
                               then 1
                               else 0
                 c2v 'B' = if ( isABox . family $ distF )
                                then 1
                                else 0
                 c2v _   = error "Error in string specifying order for selection of given clause\n."
                 distF   = distFormula c
