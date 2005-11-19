----------------------------------------------------
--                                                --
-- RulePremises.hs:                               --
-- Holds candidate premises for a rule, classifed --
-- in main premise and aux premise.               --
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

module RulePremises (
    -- types
    RulePremises,

    -- constructors
    emptyRP,

    -- manipulators
    addMainPremise, addAuxPremise, removeMainPremise, removeAuxPremise,

    -- observers
    mainPremises, auxPremises,

    --
    toListOfClauses

) where

{- Imported Own Types -}
import Base(commaSeparateHdr)
import ComplClauseSet(TaggedClause, tag, asSelClause)

import SimpleClause(SimpleClause)

import SelClause(toSimpleClause)

newtype RulePremises = RP ([TaggedClause], [TaggedClause])


emptyRP :: RulePremises
emptyRP = RP ([], [])

addMainPremise :: TaggedClause -> RulePremises -> RulePremises
addMainPremise tc (RP (mrps, arps)) = RP (tc:mrps, arps)

addAuxPremise :: TaggedClause -> RulePremises -> RulePremises
addAuxPremise tc (RP (mrps, arps)) = RP (mrps, tc:arps)

removeMainPremise :: TaggedClause -> RulePremises -> RulePremises
removeMainPremise tc (RP (mrps, arps)) = RP (mrps', arps)
    where mrps' = filter ((tcTag /=) . tag) mrps
          tcTag = tag tc


removeAuxPremise :: TaggedClause -> RulePremises -> RulePremises
removeAuxPremise tc (RP (mrps, arps)) = RP (mrps, arps')
    where arps' = filter ((tcTag /=) . tag) arps
          tcTag = tag tc

mainPremises :: RulePremises -> [TaggedClause]
mainPremises (RP (mrps, _)) = mrps

auxPremises :: RulePremises -> [TaggedClause]
auxPremises (RP (_, arps)) = arps


instance Show RulePremises where
    show (RP (mrps, arps)) = (commaSeparateHdr "    Main: { " mrps) ++ " }\n" ++
                             (commaSeparateHdr "     Aux: { " arps) ++ " }"

toListOfClauses :: RulePremises -> [SimpleClause]
toListOfClauses (RP (mrps, arps)) = toListOfClauses' mrps ++ toListOfClauses' arps
    where toListOfClauses' = map (SelClause.toSimpleClause . asSelClause)

{-
showSave :: RulePremises -> String
showSave (RP (mrps, arps)) = concat (intersperse ";\n" ((map (SelClause.showSave . asSelClause) mrps) ++
                                                        (map (SelClause.showSave . asSelClause) arps)))
-}
