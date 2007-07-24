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
    allClauses, allClausesIndexByNom, clauses, clausesByFamily,

    -- indexes
    atNomNegPropIndex, atNomPropIndex, eqNomIndex, notEqNomIndex, atNomBoxIndex, atNomBoxInvIndex,
    relNomIndex, relInvNomIndex, relTargetNomIndex, relInvTargetNomIndex
) where

import Data.Maybe(fromMaybe)

import Data.Map(Map)
import qualified Data.Map as Map(empty, insertWith, adjust, elems, singleton, lookup)

import HyLoRes.Util(filterFirst)

import HyLoRes.Formula(Nominal, prefix, targetNom, Prop, proposition, Rel, relation, removePrefix)
import HyLoRes.Formula.Family(FormulaFamily(..))

import HyLoRes.Util.Classify(classifyBy)

import HyLoRes.Clause.FullClause(FullClause, clauseId, distFormula)

data InUseClauseSet = IU { atNomPropIndex       :: InUseIndex Prop,
                           atNomNegPropIndex    :: InUseIndex Prop,
                           eqNomIndex           :: InUseIndex Nominal,
                           notEqNomIndex        :: InUseIndex Nominal,
                           atNomBoxIndex        :: InUseIndex Rel,
                           atNomBoxInvIndex     :: InUseIndex Rel,
                           relNomIndex          :: InUseIndex Rel,
                           relInvNomIndex       :: InUseIndex Rel,
                           relTargetNomIndex    :: InUseIndex Rel,
                           relInvTargetNomIndex :: InUseIndex Rel}


data InUseIndex k = InUseIndex {d       :: Map Nominal (Map k [FullClause]),
                                giveNom :: FullClause -> Nominal,
                                giveKey :: FullClause -> k}

newIndex :: (FullClause -> Nominal) -> (FullClause -> k) -> InUseIndex k
newIndex f g = InUseIndex {d = Map.empty, giveNom = f, giveKey = g}

newSet :: InUseClauseSet
newSet = IU { atNomPropIndex       = newIndex (prefix    . distFormula) (proposition . removePrefix . distFormula),
              atNomNegPropIndex    = newIndex (prefix    . distFormula) (proposition . removePrefix . distFormula),
              eqNomIndex           = newIndex (prefix    . distFormula) (                 targetNom . distFormula),
              notEqNomIndex        = newIndex (prefix    . distFormula) (                 targetNom . distFormula),
              atNomBoxIndex        = newIndex (prefix    . distFormula) (relation    . removePrefix . distFormula),
              atNomBoxInvIndex     = newIndex (prefix    . distFormula) (relation    . removePrefix . distFormula),
              relNomIndex          = newIndex (prefix    . distFormula) (relation    . removePrefix . distFormula),
              relInvNomIndex       = newIndex (prefix    . distFormula) (relation    . removePrefix . distFormula),
              relTargetNomIndex    = newIndex (targetNom . distFormula) (relation    . removePrefix . distFormula),
              relInvTargetNomIndex = newIndex (targetNom . distFormula) (relation    . removePrefix . distFormula) }


add :: (Ord k) => FullClause -> InUseIndex k -> InUseIndex k
add cl index = index {d = addToIndex (giveNom index cl) (giveKey index) (d index)} 
    where addToIndex nom f = Map.insertWith (\_ -> classifyBy f cl)  nom (Map.singleton (f cl) [cl])


{- remove: Given

  - a FullClause cl
  - an InUseIndex index

  removes from index the (first) clause with an id matching giveKey cl, if any.
-}
remove :: (Ord k) => FullClause ->  InUseIndex k -> InUseIndex k
remove cl index = index { d = removeFromIndex (giveNom index cl) (giveKey index) (d index)}
    where removeFromIndex nom f = Map.adjust (removeClause (f cl)) nom
          removeClause          = Map.adjust (filterFirst ((clId ==) . clauseId))
          clId                  = clauseId cl

allClauses :: InUseClauseSet -> [FullClause]
allClauses cs =  concat [allClausesIndex (atNomPropIndex cs),
                         allClausesIndex (atNomNegPropIndex cs),
                         allClausesIndex (eqNomIndex cs),
                         allClausesIndex (notEqNomIndex cs),
                         allClausesIndex (atNomBoxIndex cs),
                         allClausesIndex (atNomBoxInvIndex cs),
                         allClausesIndex (relNomIndex cs),
                         allClausesIndex (relInvNomIndex cs)]

allClausesIndex :: InUseIndex k -> [FullClause]
allClausesIndex = concat . concatMap Map.elems . Map.elems . d

allClausesIndexByNom :: Nominal -> InUseIndex k -> [FullClause]
allClausesIndexByNom nom index = do iuIdx <- Map.lookup nom (d index)
                                    concat . Map.elems $ iuIdx

clauses :: (Ord k) => Nominal -> k -> InUseIndex k -> [FullClause]
clauses nom k index = fromMaybe [] $ do iuIdx <- Map.lookup nom (d index)
                                        Map.lookup k iuIdx


clausesByFamily :: InUseClauseSet -> [(FormulaFamily, [FullClause])]
clausesByFamily inUse = [(AtnP,       allClausesIndex $ atNomPropIndex    inUse),
                         (AtnNotP,    allClausesIndex $ atNomNegPropIndex inUse ),
                         (Eqnm,       allClausesIndex $ eqNomIndex        inUse),
                         (Neqnm,      allClausesIndex $ notEqNomIndex     inUse),
                         (AtnBoxF,    allClausesIndex $ atNomBoxIndex     inUse),
                         (AtnBoxInvF, allClausesIndex $ atNomBoxInvIndex  inUse),
                         (Relnm,      allClausesIndex $ relNomIndex       inUse),
                         (RelInvnm,   allClausesIndex $ relInvNomIndex    inUse)]
