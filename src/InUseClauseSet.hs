----------------------------------------------------
--                                                --
-- InUseClauseSet.hs:                             --
-- A set of TaggedClauses classified by the       --
-- family of the distinguished formula            --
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
module InUseClauseSet (
    -- types
    InUseClauseSet,

    -- constructors
    newSet,

    -- manipulators
    add, remove,

    -- observers
    clausesByFamily, clausesByFamilies, toList, allClauses,

    --other
    showSave

) where

import Data.Map(Map)
import qualified Data.Map as Map(empty, insertWith, adjust, findWithDefault, toList, elems)

import Data.List(intersperse)

import Base(filterFirst)

import FormulaFamily(FormulaFamily)
import Formula(Formula, family)

import SelClause(distFormula, toSimpleClause)
import ComplClauseSet(TaggedClause, tag, asSelClause)

import SimpleClause(SimpleClause)
import qualified SimpleClause as SC(showSave, renameNominalsClause)

newtype InUseClauseSet = IU (Map FormulaFamily [TaggedClause])


newSet :: InUseClauseSet
newSet = IU Map.empty

{- add: Given

  - a tagged clause cl
  - an InUseClauseSet cs

  adds the given clause to the clause set, indexed by the FormulaFamily
  of the distinguished formula. As a precondition, the new clause
  shouldn't be already in the set.
-}
add :: TaggedClause -> InUseClauseSet -> InUseClauseSet
add cl (IU cs) = IU $ Map.insertWith (const (cl:)) distFamily [cl] cs
    where distFamily = family . distFormula . asSelClause $ cl

{- remove: Given

  - a tagged clause cl
  - an InUseClauseSet cs

  removes from cs the (first) clause with a tag matching cl's, if any.
-}
remove :: TaggedClause -> InUseClauseSet -> InUseClauseSet
remove cl (IU cs) = IU $ Map.adjust removeFirstMatch distFamily cs
    where removeFirstMatch = filterFirst ((tagCl ==) . tag)
          distFamily       = family . distFormula . asSelClause $ cl
          tagCl            = tag cl

{- clausesByFamily: Given

  - a formula family fam
  - an InUseClauseSet cs

  returns a list with all the clauses whose distinguished formula belongs to
  the family fam -}
clausesByFamily :: FormulaFamily -> InUseClauseSet -> [TaggedClause]
clausesByFamily fam (IU cs) = Map.findWithDefault [] fam cs

clausesByFamilies :: [FormulaFamily] -> InUseClauseSet -> [TaggedClause]
clausesByFamilies families iu = concatMap (flip clausesByFamily iu) families

allClauses :: InUseClauseSet -> [TaggedClause]
allClauses (IU cs) = concat . Map.elems $ cs

toList :: InUseClauseSet -> [(FormulaFamily, [TaggedClause])]
toList (IU cs) = Map.toList cs

showSave :: InUseClauseSet -> String
showSave cs = "begin\n" ++
              (concat (intersperse ";\n" (map (SC.showSave) lc'))) ++
              "\nend\n"
    where lc  = map (toSimpleClause . asSelClause) .  allClauses $ cs
          lc' = renameNominals (-1) Map.empty lc


renameNominals :: Int -> Map Formula Int -> [SimpleClause] -> [SimpleClause]
renameNominals _ _ [] = []
renameNominals n f (cl:lcl) = let
                               (nn, fn, cln) = SC.renameNominalsClause n f cl
                               in cln:(renameNominals nn fn lcl)

