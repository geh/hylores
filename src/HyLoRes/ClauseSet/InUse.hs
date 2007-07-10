----------------------------------------------------
--                                                --
-- HyLoRes.ClauseSet.InUse:                       --
-- A set of FullClauses classified by the         --
-- family of the distinguished formula            --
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
module HyLoRes.ClauseSet.InUse(
    -- types
    InUseClauseSet,

    -- constructors
    newSet,

    -- manipulators
    add, remove,

    -- observers
    allClauses, clauses,

    -- indexes
    atNomNegPropIndex, atNomPropIndex
) where

import Data.Map(Map)
import qualified Data.Map as Map(empty, insertWith, adjust, findWithDefault, elems, singleton)

import HyLoRes.Util(filterFirst)

import HyLoRes.Formula(Nominal, targetNom, Prop, proposition)
import HyLoRes.Formula.Family()

import HyLoRes.Util.Classify(classifyBy)

import HyLoRes.Clause.FullClause(FullClause, clauseId, distFormula)

data InUseClauseSet = IU { atNomPropIndex :: InUseIndex Prop, atNomNegPropIndex :: InUseIndex Prop }


data InUseIndex k = InUseIndex {d :: Map Nominal (Map k [FullClause]), giveNom :: FullClause -> Nominal, giveKey :: FullClause -> k}

newIndex :: (FullClause -> Nominal) -> (FullClause -> k) -> InUseIndex k
newIndex f g = InUseIndex {d = Map.empty, giveNom = f, giveKey = g}

newSet :: InUseClauseSet
newSet = IU { atNomPropIndex = newIndex (targetNom . distFormula) (proposition . distFormula),
		atNomNegPropIndex = newIndex (targetNom . distFormula) (proposition . distFormula) }



add :: (Ord k) => FullClause -> InUseIndex k -> InUseIndex k
add cl index = index {d = addToIndex (giveNom index cl) (giveKey index) cl  (d index)} 
	

addToIndex :: (Ord k) => Nominal -> (FullClause -> k) -> FullClause -> Map Nominal (Map k [FullClause]) -> Map Nominal (Map k [FullClause])
addToIndex  nom f cl  = Map.insertWith classify  nom (Map.singleton (f cl) [cl])
	where classify _= classifyBy f cl

{- remove: Given

  - a FullClause cl
  - an InUseIndex index

  removes from index the (first) clause with an id matching giveKey cl, if any.
-}
remove :: (Ord k) => FullClause ->  InUseIndex k -> InUseIndex k
remove cl index = index { d = removeFromIndex (giveNom index cl) (giveKey index) cl (d index)}

removeFromIndex :: (Ord k) => Nominal -> (FullClause -> k) -> FullClause -> Map Nominal (Map k [FullClause]) -> Map Nominal (Map k [FullClause])
removeFromIndex nom f cl m = Map.adjust (removeClause (f cl) cl) nom m

removeClause :: (Ord k) => k -> FullClause -> Map k [FullClause] -> Map k [FullClause]
removeClause key cl m = Map.adjust (filterFirst ((clId ==) . clauseId))  key m
	where clId = clauseId cl

allClauses :: InUseClauseSet -> [FullClause]
allClauses cs =  (allClausesIndex (atNomPropIndex cs)) ++  (allClausesIndex (atNomNegPropIndex cs))

allClausesIndex :: InUseIndex k -> [FullClause]
allClausesIndex index =  concat (map concat (map Map.elems (Map.elems $ d index)))


clauses :: (Ord k) => InUseIndex k -> Nominal -> k ->[FullClause]
clauses index nom k =  Map.findWithDefault [] k (Map.findWithDefault Map.empty nom (d index))

-- showSave :: InUseClauseSet -> String
-- showSave cs = "begin\n" ++
--               (concat (intersperse ";\n" (map (SC.showSave) lc'))) ++
--               "\nend\n"
--     where lc  = map (toSimpleClause . asSelClause) .  allClauses $ cs
--           lc' = renameNominals (-1) Map.empty lc
--
--
-- renameNominals :: Int -> Map Formula Int -> [SimpleClause] -> [SimpleClause]
-- renameNominals _ _ [] = []
-- renameNominals n f (cl:lcl) = let
--                                (nn, fn, cln) = SC.renameNominalsClause n f cl
--                                in cln:(renameNominals nn fn lcl)
