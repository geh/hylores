----------------------------------------------------
--                                                --
-- InUseClauseSet.hs:                             --
-- A set of FullClauses classified by the         --
-- family of the distinguished formula            --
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
module InUseClauseSet (
    -- types
    InUseClauseSet,

    -- constructors
    newSet,

    -- manipulators
    add, remove,

    -- observers
    clausesByFamily, clausesByFamilies, toList, allClauses
) where

import Data.Map(Map)
import qualified Data.Map as Map(empty, insertWith, adjust, findWithDefault, toList, elems)

import Base(filterFirst)

import FormulaFamily(FormulaFamily)
import Formula(family)

import FullClause(FullClause, clauseId, distFormula)

newtype InUseClauseSet = IU (Map FormulaFamily [FullClause])


newSet :: InUseClauseSet
newSet = IU Map.empty

{- add: Given

  - a FullClause cl
  - an InUseClauseSet cs

  adds the given clause to the clause set, indexed by the FormulaFamily
  of the distinguished formula. As a precondition, the new clause
  shouldn't be already in the set.
-}
add :: FullClause -> InUseClauseSet -> InUseClauseSet
add cl (IU cs) = IU $ Map.insertWith (const (cl:)) distFamily [cl] cs
    where distFamily = family . distFormula $ cl

{- remove: Given

  - a FullClause cl
  - an InUseClauseSet cs

  removes from cs the (first) clause with an id matching cl's, if any.
-}
remove :: FullClause -> InUseClauseSet -> InUseClauseSet
remove cl (IU cs) = IU $ Map.adjust removeFirstMatch distFamily cs
    where removeFirstMatch = filterFirst ((clId ==) . clauseId)
          distFamily       = family . distFormula $ cl
          clId             = clauseId cl

{- clausesByFamily: Given

  - a formula family fam
  - an InUseClauseSet cs

  returns a list with all the clauses whose distinguished formula belongs to
  the family fam -}
clausesByFamily :: FormulaFamily -> InUseClauseSet -> [FullClause]
clausesByFamily fam (IU cs) = Map.findWithDefault [] fam cs

clausesByFamilies :: [FormulaFamily] -> InUseClauseSet -> [FullClause]
clausesByFamilies families iu = concatMap (flip clausesByFamily iu) families

allClauses :: InUseClauseSet -> [FullClause]
allClauses (IU cs) = concat . Map.elems $ cs

toList :: InUseClauseSet -> [(FormulaFamily, [FullClause])]
toList (IU cs) = Map.toList cs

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

