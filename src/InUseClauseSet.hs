----------------------------------------------------
--                                                --
-- InUseClauseSet.hs:                             --
-- A set of TaggedClauses classified by the role  --
-- each clause can take in an inference. Also     --
-- contains information to block the DIA rule     --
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
    candidatesToMainInRes, candidatesToAuxInRes,
    candidatesToMainInParam, candidatesToAuxInParam,
    candidatesToMainInBox, candidatesToAuxInBox,

    --other
    InUseClauseSet.showSave

) where

import qualified Data.Map as Map (Map, empty)

import List(intersperse)

{- Imported Own Types -}
import Formula(Formula, FormulaFamily(..), family)

import RulePremises (RulePremises,
                     auxPremises,
                     removeAuxPremise,
                     addAuxPremise,
                     mainPremises,
                     removeMainPremise,
                     addMainPremise,
                     emptyRP,
                     toListOfClauses)
import qualified SelClause as SC
import ComplClauseSet(TaggedClause, asSelClause)

import SimpleClause(SimpleClause, showSave, renameNominalsClause)

data InUseClauseSet = IU {
                          resRule   :: RulePremises,   -- RES rule (except those that also param aux)
                          paramRule :: RulePremises,   -- PARAM rule
                          boxRule   :: RulePremises    -- BOX rule
                         }


newSet :: InUseClauseSet
newSet = IU{resRule = emptyRP,
            paramRule = emptyRP,
            boxRule = emptyRP
            }

{- add: Given

  - a tagged clause tc
  - an InUseClauseSet cs

  adds the given clause to the clause set (classifying it, and saving it in the
  ordered tree structure). As a precondition, the new clause shouldn't be already
  in the set.
-}
add :: TaggedClause -> InUseClauseSet -> InUseClauseSet
add tc cs = case family distF of
                Eqnm    -> cs{paramRule = addX (paramRule cs)}
                Neqnm   -> cs{resRule = addM (resRule cs)}
                AtnP    -> cs{resRule = addX (resRule cs)}
                AtnNotP -> cs{resRule = addM (resRule cs)}
                Relnm   -> cs{boxRule = addX (boxRule cs)}
                AtnBoxF -> cs{boxRule = addM (boxRule cs)}
                _       -> cs
     where distF = SC.distFormula . asSelClause $ tc
           addM  = addMainPremise tc
           addX  = addAuxPremise tc

{- remove: Given

  - a tagged clause tc
  - an InUseClauseSet cs

  removes tc from cs, if present
-}
remove :: TaggedClause -> InUseClauseSet -> InUseClauseSet
remove tc cs = case family distF of
                   Eqnm    -> cs{paramRule = removeX (paramRule cs)}
                   Neqnm   -> cs{resRule = removeM (resRule cs)}
                   AtnP    -> cs{resRule = removeX (resRule cs)}
                   AtnNotP -> cs{resRule = removeM (resRule cs)}
                   Relnm   -> cs{boxRule = removeX (boxRule cs)}
                   AtnBoxF -> cs{boxRule = removeM (boxRule cs)}
                   _       -> cs
     where distF    = SC.distFormula . asSelClause $ tc
           removeM  = removeMainPremise tc
           removeX  = removeAuxPremise tc



{- candidatesToMainInRes: Given

  - an InUseClauseSet cs

  returns the list of tagged clauses in cs that can be a main
  premise of the RES rule.
-}
candidatesToMainInRes :: InUseClauseSet -> [TaggedClause]
candidatesToMainInRes cs = mainPremises (resRule cs)


{- candidatesToAuxInRes: Given

  - an InUseClauseSet cs

  returns the list of tagged clauses in cs that can be an
  auxiliary premise of the RES rule.
-}
candidatesToAuxInRes :: InUseClauseSet -> [TaggedClause]
candidatesToAuxInRes cs = (auxPremises (resRule cs)) ++ (auxPremises (paramRule cs))


{- candidatesToMainInParam: Given

  - an InUseClauseSet cs

  returns the list of tagged clauses in cs that can be a
  main premise of the PARAM rule.
-}
candidatesToMainInParam :: InUseClauseSet -> [TaggedClause]
candidatesToMainInParam cs = mr++ar++ap++mb++ab
    where mr = mainPremises (resRule cs)
          ar = auxPremises (resRule cs)
          ap = auxPremises (paramRule cs)
          mb = mainPremises (boxRule cs)
          ab = auxPremises (boxRule cs)

{- candidatesToAuxInParam: Given

  - an InUseClauseSet cs

  returns the list of tagged clauses in cs that can be an
  auxiliary premise of the PARAM rule.
-}
candidatesToAuxInParam :: InUseClauseSet -> [TaggedClause]
candidatesToAuxInParam cs = auxPremises (paramRule cs)


{- candidatesToMainInBox: Given

  - an InUseClauseSet cs

  returns the list of tagged clauses in cs that can be a main
  premise of the BOX rule.
-}
candidatesToMainInBox :: InUseClauseSet -> [TaggedClause]
candidatesToMainInBox cs = mainPremises (boxRule cs)


{- candidatesToAuxInBox: Given

  - an InUseClauseSet cs

  returns the list of tagged clauses in cs that can be an
  auxiliary premise of the BOX rule.
-}
candidatesToAuxInBox :: InUseClauseSet -> [TaggedClause]
candidatesToAuxInBox cs = auxPremises (boxRule cs)


instance Show InUseClauseSet
    where show cs = "InUse:" ++
                    "\n  RES:\n" ++ (show (resRule cs)) ++
                    "\n  PAR:\n" ++ (show (paramRule cs)) ++
                    "\n  BOX:\n" ++ (show (boxRule cs)) ++ "\n"


toListOfClauses :: InUseClauseSet -> [SimpleClause]
toListOfClauses cs = (RulePremises.toListOfClauses (resRule cs)) ++
                     (RulePremises.toListOfClauses (paramRule cs)) ++
                     (RulePremises.toListOfClauses (boxRule cs))

showSave :: InUseClauseSet -> String
showSave cs = let
              lc = InUseClauseSet.toListOfClauses cs
              lc' = renameNominals (-1) Map.empty lc
              in "begin\n" ++
                 (concat (intersperse ";\n" (map (SimpleClause.showSave) lc'))) ++
                 "\nend\n"

renameNominals :: Int -> Map.Map Formula Int -> [SimpleClause] -> [SimpleClause]
renameNominals _ _ [] = []
renameNominals n f (cl:lcl) = let
                               (nn, fn, cln) = renameNominalsClause n f cl
                               in cln:(renameNominals nn fn lcl)

