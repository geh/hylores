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
    clausesByFamily, clausesByFamilies, toList, allClauses, clausesByFamilyTarget, clausesByFamiliesTarget
) where

import Data.List(nub)
import Data.Map(Map)
import qualified Data.Map as Map(empty, insertWith, adjust, findWithDefault, toList, elems)

import HyLoRes.Util(filterFirst)

import HyLoRes.Formula(family, Nominal, prefix, targetNom)
import HyLoRes.Formula.Family(FormulaFamily, isRel)

import HyLoRes.Clause.FullClause(FullClause, clauseId, distFormula)

newtype FamilyMap = FM (Map FormulaFamily [FullClause])
newtype InUseClauseSet = IU (Map Nominal FamilyMap , Map Nominal FamilyMap)

newSet :: InUseClauseSet
newSet = IU (Map.empty , Map.empty)

newFM :: FamilyMap
newFM = FM Map.empty

{- add: Given

  - a FullClause cl
  - an InUseClauseSet cs

  adds the given clause to the clause set, indexed by the FormulaFamily
  of the distinguished formula. As a precondition, the new clause
  shouldn't be already in the set.
-}
addFM :: FullClause -> FamilyMap -> FamilyMap
addFM cl (FM cs) = FM $ Map.insertWith (const (cl:)) distFamily [cl] cs
    where distFamily = family . distFormula $ cl

add :: FullClause -> InUseClauseSet -> InUseClauseSet
add cl (IU ( cs , cst))
    | (isRel . family . distFormula $ cl) = IU (Map.insertWith f (prefix    . distFormula $ cl) (addFM cl newFM) cs,
                                                Map.insertWith f (targetNom . distFormula $ cl) (addFM cl newFM) cst)
    | otherwise                           = IU (Map.insertWith f (prefix    . distFormula $ cl) (addFM cl newFM) cs, cst)
    where f _ = addFM cl

{- remove: Given

  - a FullClause cl
  - an InUseClauseSet cs

  removes from cs the (first) clause with an id matching cl's, if any.
-}
remove :: FullClause -> InUseClauseSet -> InUseClauseSet
remove cl (IU (cs,cst))
    | (isRel . family . distFormula $ cl) = IU (Map.adjust (removeFM cl) nomFormula  cs,
                                                Map.adjust (removeFM cl) targetNomFormula cst)
    | otherwise = IU $ ( Map.adjust (removeFM cl) nomFormula  cs , cst)
    where nomFormula = prefix . distFormula $ cl
          targetNomFormula = targetNom . distFormula $ cl

removeFM :: FullClause -> FamilyMap -> FamilyMap
removeFM cl (FM fm) = FM $ Map.adjust removeFirstMatch distFamily fm
    where removeFirstMatch = filterFirst ((clId ==) . clauseId)
          distFamily       = family . distFormula $ cl
          clId             = clauseId cl

toMap :: FamilyMap -> Map FormulaFamily [FullClause]
toMap (FM fm) = fm

{- clausesByFamily: Given

  - a formula family fam
  - an InUseClauseSet cs

  returns a list with all the clauses whose distinguished formula belongs to
  the family fam -}
clausesByFamily :: FormulaFamily -> Nominal -> InUseClauseSet -> [FullClause]
clausesByFamily fam nom (IU (cs, _)) = getFrom cs
    where getFrom = Map.findWithDefault [] fam . toMap . Map.findWithDefault newFM nom

clausesByFamilyTarget :: FormulaFamily -> Nominal -> InUseClauseSet -> [FullClause]
clausesByFamilyTarget fam nom (IU (_, cst)) = getFrom cst
    where getFrom = Map.findWithDefault [] fam . toMap . Map.findWithDefault newFM nom

clausesByFamilies :: [FormulaFamily] -> Nominal -> InUseClauseSet -> [FullClause]
clausesByFamilies families nom iu = nub $ concatMap (\ff -> clausesByFamily ff nom iu) families

clausesByFamiliesTarget :: [FormulaFamily] -> Nominal -> InUseClauseSet -> [FullClause]
clausesByFamiliesTarget families nom iu = nub $ concatMap (\ff -> clausesByFamilyTarget ff nom iu) families

allClauses :: InUseClauseSet -> [FullClause]
allClauses cs = nub $ concatMap allClausesFM (allFormulaFamilies cs)

allFormulaFamilies :: InUseClauseSet  -> [FamilyMap]
allFormulaFamilies (IU (cs, cst)) = (Map.elems $ cs) ++ ( Map.elems $ cst)

allClausesFM :: FamilyMap -> [FullClause]
allClausesFM (FM fm) = concat . Map.elems $ fm

toList :: InUseClauseSet -> [(FormulaFamily, [FullClause])]
toList cs = concatMap famClause (allFormulaFamilies cs)
    where famClause (FM fm) = Map.toList fm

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

