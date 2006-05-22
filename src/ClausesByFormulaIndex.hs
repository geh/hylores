----------------------------------------------------
--                                                --
-- ClausesByFormulaIndex.hs:                      --
-- This is an index that allows to retrieve the   --
-- id of all the clauses that contain a given     --
-- formula id. It implements a [hopefully] fast   --
-- backwards subsumption check.                   --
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
module ClausesByFormulaIndex(ClausesByFormulaIndex, SetOfClauseIds,
                             emptyIndex,
                             addToIndex, addToIndexLookupSubs,
                             removeFromIndex)
where

import Data.IntMap(IntMap)
import qualified Data.IntMap as Map(empty, insertWith, insertLookupWithKey, update)

import Data.IntSet(IntSet)
import qualified Data.IntSet as Set(empty, singleton, insert, delete, intersection, size, null)

import Control.Monad(guard)
import Control.Monad.State(State, runState, get, put)

import Data.Maybe(fromMaybe)
import Data.List(sortBy, foldl', foldl1')

import Base(compareUsing)

import SelClause(IFormula, asIFormulaList)
import ComplClauseSet(TaggedClause, ClauseId, tag, asSelClause)

type SetOfClauseIds = IntSet

newtype ClausesByFormulaIndex = I{asDict :: IntMap SetOfClauseIds}


emptyIndex :: ClausesByFormulaIndex
emptyIndex = I Map.empty

addToIndex :: TaggedClause -> ClausesByFormulaIndex -> ClausesByFormulaIndex
addToIndex cl (I cbf) = I (foldl' (flip f) cbf iForms)
    where f ifrm = Map.insertWith (const $ Set.insert clId) ifrm (Set.singleton clId)
          iForms = asIFormulaList . asSelClause $ cl
          clId   = tag cl

addToIndexLookupSubs :: TaggedClause -> ClausesByFormulaIndex -> (SetOfClauseIds, ClausesByFormulaIndex)
addToIndexLookupSubs cl = runState $
                              do
                                  let clId = tag cl
                                  let iformulaList = asIFormulaList . asSelClause $ cl
                                  subsCandidates <- mapM (insertLookupClause clId) iformulaList
                                  -- I will be using the fact that:
                                  -- "Intersection is more efficient on (bigset intersection smallset)."
                                  -- (from the Data.Set documentation)
                                  let sortedCandidates = sortBy (compareUsing Set.size) subsCandidates
                                  return $! foldl1' (flip Set.intersection) sortedCandidates



insertLookupClause :: ClauseId -> IFormula -> State ClausesByFormulaIndex SetOfClauseIds
insertLookupClause c f =
    do
        I st        <- get
        (prev, st') <- return $ Map.insertLookupWithKey (const . const $  Set.insert c) f (Set.singleton c) st
        put (I st')
        return $ fromMaybe Set.empty prev

removeFromIndex :: TaggedClause -> ClausesByFormulaIndex -> ClausesByFormulaIndex
removeFromIndex cl idx = foldl' (remove clId) idx iFormulaList
    where clId         = tag cl
          iFormulaList = asIFormulaList . asSelClause $ cl

remove :: ClauseId -> ClausesByFormulaIndex -> IFormula -> ClausesByFormulaIndex
remove clauseId cbfi formulaId = I . Map.update removeFromSet formulaId . asDict $ cbfi
    where removeFromSet s = do
                                let s' = Set.delete clauseId s
                                guard ( not . Set.null $ s' )
                                return s'