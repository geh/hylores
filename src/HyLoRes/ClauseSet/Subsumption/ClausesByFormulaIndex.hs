--------------------------------------------------------------
--                                                          --
-- HyLoRes.ClauseSet.Subsumption.ClausesByFormulaIndex:     --
-- This is an index that allows to retrieve the             --
-- id of all the clauses that contain a given               --
-- formula id. It implements a [hopefully] fast             --
-- backwards subsumption check.                             --
--                                                          --
--------------------------------------------------------------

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
module HyLoRes.ClauseSet.Subsumption.ClausesByFormulaIndex(
    ClausesByFormulaIndex, SetOfClauseIds,
    emptyIndex,
    addToIndex, addToIndexLookupSubs,
    removeFromIndex)
where

import Control.Monad(guard)
import Control.Monad.State(State, runState, get, put)

import Data.Maybe(fromMaybe)
import Data.List(sortBy, foldl', foldl1')


import Data.EnumMap ( EnumMap )
import qualified Data.EnumMap as Map ( empty, insertWith, insertLookupWithKey, update )

import Data.EnumSet ( EnumSet )
import qualified Data.EnumSet as Set ( empty, singleton,
                                       insert, delete, intersection,
                                       size, null )

import HyLoRes.Util ( compareUsing )

import HyLoRes.Clause.FullClause ( FullClause, IFormula, ClauseId,
                                   clauseId, toIFormulaList )

type SetOfClauseIds = EnumSet ClauseId

newtype ClausesByFormulaIndex = I{asDict :: EnumMap IFormula SetOfClauseIds}


emptyIndex :: ClausesByFormulaIndex
emptyIndex = I Map.empty

addToIndex :: FullClause cmp f -> ClausesByFormulaIndex -> ClausesByFormulaIndex
addToIndex cl (I cbf) = I (foldl' (flip f) cbf iForms)
    where f ifrm = Map.insertWith (const $ Set.insert clId) ifrm (Set.singleton clId)
          iForms = toIFormulaList cl
          clId   = clauseId $ cl

addToIndexLookupSubs :: FullClause cmp f -> ClausesByFormulaIndex -> (SetOfClauseIds, ClausesByFormulaIndex)
addToIndexLookupSubs cl = runState $
                              do
                                  let clId = clauseId cl
                                  let iformulaList = toIFormulaList cl
                                  subsCandidates <- mapM (insertLookupClause clId) iformulaList
                                  -- I will be using the fact that:
                                  -- "Intersection is more efficient on (bigset intersection smallset)."
                                  -- (from the Data.Set documentation)
                                  let sortedCandidates = sortBy (compareUsing Set.size) subsCandidates
                                  return $! foldl1' (flip Set.intersection) sortedCandidates

insertLookupClause :: ClauseId -> IFormula -> State ClausesByFormulaIndex SetOfClauseIds
insertLookupClause c f =
    do  I st        <- get
        (prev, st') <- return $ Map.insertLookupWithKey (const . const $  Set.insert c) f (Set.singleton c) st
        put (I st')
        return $ fromMaybe Set.empty prev

removeFromIndex :: FullClause cmp f -> ClausesByFormulaIndex -> ClausesByFormulaIndex
removeFromIndex cl idx = foldl' (remove clId) idx iFormulaList
    where clId         = clauseId cl
          iFormulaList = toIFormulaList cl

remove :: ClauseId -> ClausesByFormulaIndex -> IFormula -> ClausesByFormulaIndex
remove clId cbfi formulaId = I . Map.update removeFromSet formulaId . asDict $ cbfi
    where removeFromSet s = do
                                let s' = Set.delete clId s
                                guard ( not . Set.null $ s' )
                                return s'
