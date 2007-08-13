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
    allClauses, clausesByNom, clauses, allClausesByFamily,

    -- indexes
    atNomIdx,    atNegNomIdx,
    atPropIdx,   atNegPropIdx,
    atDiaNomIdx, atDiaNomRevIdx,
    atBoxFIdx,
)

where

import Data.Maybe(fromMaybe)

import Data.Map(Map)
import qualified Data.Map as Map(empty, insertWith, adjust, elems, singleton, lookup)

import HyLoRes.Util(filterFirst)

import HyLoRes.Formula ( IsOrdering, NomSymbol, PropSymbol, RelSymbol,
                         At, Nom, Prop, Neg, Box, Diam, Opaque,
                         label, symbol, relSymbol, flatten, subf )

import HyLoRes.Util.Classify ( classifyBy )

import HyLoRes.Clause.FullClause ( FullClause, clauseId, distFormula, opaqueClause,
                                   doCase, defaultIs, AtFormulaCases(..) )


data InUseClauseSet cmp = IU {atNomIdx       :: InUseIdx cmp (At Nom Nom)          (NomSymbol  cmp),
                              atNegNomIdx    :: InUseIdx cmp (At Nom (Neg Nom))    (NomSymbol  cmp),
                              atPropIdx      :: InUseIdx cmp (At Nom Prop)         (PropSymbol cmp),
                              atNegPropIdx   :: InUseIdx cmp (At Nom (Neg Prop))   (PropSymbol cmp),
                              atBoxFIdx      :: InUseIdx cmp (At Nom (Box Opaque)) (RelSymbol  cmp),
                              atDiaNomIdx    :: InUseIdx cmp (At Nom (Diam Nom))   (RelSymbol  cmp),
                              atDiaNomRevIdx :: InUseIdx cmp (At Nom (Diam Nom))   (RelSymbol  cmp)}

data InUseIdx cmp f k = InUseIdx {asMap     :: Map (NomSymbol cmp) (Map k [FullClause cmp f]),
                                  nomPicker :: FullClause cmp f -> NomSymbol cmp,
                                  keyPicker :: FullClause cmp f -> k}

newIdx :: (FullClause cmp f -> NomSymbol cmp) -> (FullClause cmp f -> k) -> InUseIdx cmp f k
newIdx f g = InUseIdx {asMap = Map.empty, nomPicker = f, keyPicker = g}

newSet :: InUseClauseSet cmp
newSet = IU {atNomIdx       = newIdx (fst  . flatten . distFormula) (snd  . flatten . distFormula),
             atNegNomIdx    = newIdx (fst  . flatten . distFormula) (snd  . flatten . distFormula),
             atPropIdx      = newIdx (fst  . flatten . distFormula) (snd  . flatten . distFormula),
             atNegPropIdx   = newIdx (fst  . flatten . distFormula) (snd  . flatten . distFormula),
             atDiaNomIdx    = newIdx (fst3 . flatten . distFormula) (snd3 . flatten . distFormula),
             atDiaNomRevIdx = newIdx (thd3 . flatten . distFormula) (snd3 . flatten . distFormula),
             atBoxFIdx      = newIdx (symbol . label . distFormula) (relSymbol . subf . distFormula)}
         where fst3 (x,_,_) = x
               snd3 (_,x,_) = x
               thd3 (_,_,x) = x

addIdx :: (Ord k, IsOrdering cmp) => FullClause cmp f -> InUseIdx cmp f k -> InUseIdx cmp f k
addIdx cl idx = idx{asMap = addToMap (nomPicker idx cl) (keyPicker idx) (asMap idx)}
    where addToMap i f = Map.insertWith (\_ -> classifyBy f cl)  i (Map.singleton (f cl) [cl])

add :: IsOrdering cmp => FullClause cmp (At Nom f) -> InUseClauseSet cmp -> InUseClauseSet cmp
add cl iu =  doCase cl (defaultIs (\c -> error $ "InUse.add: can't store " ++ show c)){
                               atNom     = \c -> iu{atNomIdx       = addIdx c (atNomIdx       iu)},
                               atNegNom  = \c -> iu{atNegNomIdx    = addIdx c (atNegNomIdx    iu)},
                               atProp    = \c -> iu{atPropIdx      = addIdx c (atPropIdx      iu)},
                               atNegProp = \c -> iu{atNegPropIdx   = addIdx c (atNegPropIdx   iu)},
                               atDiamNom = \c -> iu{atDiaNomIdx    = addIdx c (atDiaNomIdx    iu),
                                                    atDiaNomRevIdx = addIdx c (atDiaNomRevIdx iu)},
                               atBoxF    = \c -> iu{atBoxFIdx      = addIdx c (atBoxFIdx      iu)}
                             }

{- remove: Given

  - a FullClause cl
  - an InUseIndex index

  removes from index the (first) clause with an id matching giveKey cl, if any.
-}
removeIdx :: (Ord k, IsOrdering cmp) => FullClause cmp f ->  InUseIdx cmp f k -> InUseIdx cmp f k
removeIdx cl idx = idx{asMap = removeFromMap (nomPicker idx cl) (keyPicker idx) (asMap idx)}
    where removeFromMap nom f = Map.adjust (removeClause (f cl)) nom
          removeClause        = Map.adjust (filterFirst ((clId ==) . clauseId))
          clId                = clauseId cl

remove :: IsOrdering cmp => FullClause cmp (At Nom f) -> InUseClauseSet cmp -> InUseClauseSet cmp
remove cl iu = doCase cl (defaultIs (\c -> error $ "InUse.remove: can't remove " ++ show c)){
                            atNom     = \c -> iu{atNomIdx       = removeIdx c (atNomIdx       iu)},
                            atNegNom  = \c -> iu{atNegNomIdx    = removeIdx c (atNegNomIdx    iu)},
                            atProp    = \c -> iu{atPropIdx      = removeIdx c (atPropIdx      iu)},
                            atNegProp = \c -> iu{atNegPropIdx   = removeIdx c (atNegPropIdx   iu)},
                            atDiamNom = \c -> iu{atDiaNomIdx    = removeIdx c (atDiaNomIdx    iu),
                                                 atDiaNomRevIdx = removeIdx c (atDiaNomRevIdx iu)},
                            atBoxF    = \c -> iu{atBoxFIdx      = removeIdx c (atBoxFIdx      iu)}
                            }

allClauses :: InUseClauseSet cmp -> [FullClause cmp (At Nom Opaque)]
allClauses cs =  concat [allClausesIdx . atPropIdx    $ cs,
                         allClausesIdx . atNegPropIdx $ cs,
                         allClausesIdx . atNomIdx     $ cs,
                         allClausesIdx . atNegNomIdx  $ cs,
                         allClausesIdx . atBoxFIdx    $ cs,
                         allClausesIdx . atDiaNomIdx  $ cs]

allClausesIdx :: InUseIdx cmp (At Nom f) k -> [FullClause cmp (At Nom Opaque)]
allClausesIdx =  map opaqueClause . concat . concatMap Map.elems . Map.elems . asMap

clausesByNom :: IsOrdering cmp => NomSymbol cmp -> InUseIdx cmp f k -> [FullClause cmp f]
clausesByNom nom idx = do m <- Map.lookup nom (asMap idx)
                          concat . Map.elems $ m

clauses :: (Ord k, IsOrdering cmp) => NomSymbol cmp -> k -> InUseIdx cmp f k -> [FullClause cmp f]
clauses nom k index = fromMaybe [] $ do m <- Map.lookup nom (asMap index)
                                        Map.lookup k m

allClausesByFamily :: InUseClauseSet cmp -> [(String, [FullClause cmp (At Nom Opaque)])]
allClausesByFamily iu = [("AtN"   , allClausesIdx . atNomIdx     $ iu),
                         ("At!N"  , allClausesIdx . atNegNomIdx  $ iu),
                         ("AtP"   , allClausesIdx . atPropIdx    $ iu),
                         ("At!P"  , allClausesIdx . atNegPropIdx $ iu),
                         ("AtDiaN", allClausesIdx . atDiaNomIdx  $ iu),
                         ("AtBoxF", allClausesIdx . atBoxFIdx    $ iu)]
