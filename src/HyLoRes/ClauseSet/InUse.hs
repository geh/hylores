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
    allClauses, clausesByNom, clauses, keys,
    allClausesByFamily, allClausesIdx, allClausesOpaquedIdx,

    -- indexes
    unitEqIdx, nonUnitEqIdx, atNegNomIdx,
    atPropIdx,   atNegPropIdx,
    atDiaNomIdx, atDiaNomRevIdx,
    atBoxFIdx,

    -- show
    showPretty,

    -- unit tests
    unit_tests
)

where

import Debug.Trace

import Test.QuickCheck          ( Arbitrary(..), sized, resize )
import HyLo.Test                ( UnitTest, runTest )
import HyLoRes.Test.AdmOrdering ( Adm4Test )
import Control.Monad            ( replicateM )

import Data.Maybe ( fromMaybe         )
import Data.List  ( sort, nub, foldl' )

import Data.Map ( Map )
import qualified Data.Map as Map

import Text.Read                       ( Read(..) )
import Text.ParserCombinators.ReadP    ( string, skipSpaces )
import Text.ParserCombinators.ReadPrec ( lift )

import HyLoRes.Formula ( IsOrdering, NomSymbol, PropSymbol, RelSymbol,
                         At, Nom, Prop, Neg, Box, Diam, Opaque,
                         label, symbol, relSym, flatten, subf )
import HyLo.Signature  ( hasInv )

import HyLoRes.Util          ( filterFirst )
import HyLoRes.Util.Classify ( classifyBy )

import HyLoRes.Clause            ( size )
import HyLoRes.Clause.FullClause ( FullClause, clauseId, distFormula,
                                   opaqueClause,
                                   doCase, defaultIs, AtFormulaCases(..) )
import qualified HyLoRes.Clause.FullClause as FC


data InUseClauseSet cmp =
    IU {unitEqIdx      :: InUseIdx cmp (At Nom Nom)          (NomSymbol  cmp),
        nonUnitEqIdx   :: InUseIdx cmp (At Nom Nom)          (NomSymbol  cmp),
        atNegNomIdx    :: InUseIdx cmp (At Nom (Neg Nom))    (NomSymbol  cmp),
        atPropIdx      :: InUseIdx cmp (At Nom Prop)         (PropSymbol cmp),
        atNegPropIdx   :: InUseIdx cmp (At Nom (Neg Prop))   (PropSymbol cmp),
        atBoxFIdx      :: InUseIdx cmp (At Nom (Box Opaque)) (RelSymbol  cmp),
        atDiaNomIdx    :: InUseIdx cmp (At Nom (Diam Nom))   (RelSymbol  cmp),
        atDiaNomRevIdx :: InUseIdx cmp (At Nom (Diam Nom))   (RelSymbol  cmp)}

data InUseIdx cmp f k =
    InUseIdx {asMap     :: Map (NomSymbol cmp) (Map k [FullClause cmp f]),
              nomPicker :: FullClause cmp f -> NomSymbol cmp,
              keyPicker :: FullClause cmp f -> k}

mkIdx :: (FullClause cmp f -> NomSymbol cmp)
      -> (FullClause cmp f -> k)
      -> InUseIdx cmp f k
mkIdx f g = InUseIdx {asMap = Map.empty, nomPicker = f, keyPicker = g}

newSet :: InUseClauseSet cmp
newSet =
    IU{unitEqIdx      = mkIdx (fst  . flatten . distF) (snd  . flatten . distF),
       nonUnitEqIdx   = mkIdx (fst  . flatten . distF) (snd  . flatten . distF),
       atNegNomIdx    = mkIdx (fst  . flatten . distF) (snd  . flatten . distF),
       atPropIdx      = mkIdx (fst  . flatten . distF) (snd  . flatten . distF),
       atNegPropIdx   = mkIdx (fst  . flatten . distF) (snd  . flatten . distF),
       atDiaNomIdx    = mkIdx (fst3 . flatten . distF) (snd3 . flatten . distF),
       atDiaNomRevIdx = mkIdx (thd3 . flatten . distF) (snd3 . flatten . distF),
       atBoxFIdx      = mkIdx (symbol . label . distF) (relSym . subf  . distF)}
    where fst3 (x,_,_) = x
          snd3 (_,x,_) = x
          thd3 (_,_,x) = x
          distF        = distFormula

addI :: (Ord k, IsOrdering cmp)
     => FullClause cmp f
     -> InUseIdx cmp f k
     -> InUseIdx cmp f k
addI cl idx = idx{asMap = addToMap (nomPicker idx cl)
                                   (keyPicker idx)
                                   (asMap idx)}
    where addToMap i f = Map.insertWith (\_ -> classifyBy f cl)
                                        i
                                        (Map.singleton (f cl) [cl])

add :: IsOrdering cmp
    => FullClause cmp (At Nom f) -> InUseClauseSet cmp -> InUseClauseSet cmp
add cl iu =
  doCase cl (defaultIs (\c -> error $ "InUse.add: can't store " ++ show c)){
              atNom     = \c -> if size c == 1
                           then iu{unitEqIdx     = addI c (unitEqIdx      iu)}
                           else iu{nonUnitEqIdx  = addI c (nonUnitEqIdx   iu)},
              atNegNom  = \c -> iu{atNegNomIdx    = addI c (atNegNomIdx    iu)},
              atProp    = \c -> iu{atPropIdx      = addI c (atPropIdx      iu)},
              atNegProp = \c -> iu{atNegPropIdx   = addI c (atNegPropIdx   iu)},
              atDiamNom = \c -> if hasInv (relSym . subf $ distFormula c)
                           then iu{atDiaNomIdx    = addI c (atDiaNomIdx    iu),
                                   atDiaNomRevIdx = addI c (atDiaNomRevIdx iu)}
                           else iu{atDiaNomIdx    = addI c (atDiaNomIdx    iu)},
              atBoxF    = \c -> iu{atBoxFIdx      = addI c (atBoxFIdx      iu)}
               }

removeI :: (Ord k, IsOrdering cmp)
        => FullClause cmp f ->  InUseIdx cmp f k -> InUseIdx cmp f k
removeI cl idx = idx{asMap = removeFromMap (nomPicker idx cl)
                                           (keyPicker idx)
                                           (asMap idx)}
    where removeFromMap nom f = Map.adjust (removeClause (f cl)) nom
          removeClause        = Map.adjust (filterFirst ((clId ==) . clauseId))
          clId                = clauseId cl

remove :: IsOrdering cmp
       => FullClause cmp (At Nom f) -> InUseClauseSet cmp -> InUseClauseSet cmp
remove cl iu =
    doCase cl (defaultIs (\_ -> iu)){
           atNom     = \c -> if size c == 1
                       then  iu{unitEqIdx     = removeI c (unitEqIdx      iu)}
                       else  iu{nonUnitEqIdx  = removeI c (nonUnitEqIdx   iu)},
           atNegNom  = \c -> iu{atNegNomIdx    = removeI c (atNegNomIdx    iu)},
           atProp    = \c -> iu{atPropIdx      = removeI c (atPropIdx      iu)},
           atNegProp = \c -> iu{atNegPropIdx   = removeI c (atNegPropIdx   iu)},
           atDiamNom = \c -> if hasInv (relSym . subf $ distFormula c)
                        then iu{atDiaNomIdx    = removeI c (atDiaNomIdx    iu),
                                atDiaNomRevIdx = removeI c (atDiaNomRevIdx iu)}
                        else iu{atDiaNomIdx    = removeI c (atDiaNomIdx    iu)},
           atBoxF    = \c -> iu{atBoxFIdx      = removeI c (atBoxFIdx      iu)}
           }
--    where errMsg c = error $ "InUse.remove: Can't remove " ++ show c

allClauses :: InUseClauseSet cmp -> [FullClause cmp (At Nom Opaque)]
allClauses iu =  concat [allClausesOpaquedIdx . atPropIdx    $ iu,
                         allClausesOpaquedIdx . atNegPropIdx $ iu,
                         allClausesOpaquedIdx . unitEqIdx    $ iu,
                         allClausesOpaquedIdx . nonUnitEqIdx $ iu,
                         allClausesOpaquedIdx . atNegNomIdx  $ iu,
                         allClausesOpaquedIdx . atBoxFIdx    $ iu,
                         allClausesOpaquedIdx . atDiaNomIdx  $ iu]

allClausesOpaquedIdx :: InUseIdx cmp (At Nom f) k
                     -> [FullClause cmp (At Nom Opaque)]
allClausesOpaquedIdx =  map opaqueClause . allClausesIdx

allClausesIdx :: InUseIdx cmp (At Nom f) k -> [FullClause cmp (At Nom f)]
allClausesIdx =  concat . concatMap Map.elems . Map.elems . asMap


clausesByNom :: IsOrdering cmp
             => NomSymbol cmp -> InUseIdx cmp f k -> [FullClause cmp f]
clausesByNom nom idx = do m <- Map.lookup nom (asMap idx)
                          concat . Map.elems $ m

clauses :: (Ord k, IsOrdering cmp)
        => NomSymbol cmp -> k -> InUseIdx cmp f k -> [FullClause cmp f]
clauses nom k index = fromMaybe [] $ do m <- Map.lookup nom (asMap index)
                                        Map.lookup k m

allClausesByFamily :: InUseClauseSet cmp
                   -> [(String, [FullClause cmp (At Nom Opaque)])]
allClausesByFamily iu = [("AtN"   , concat[
                                     allClausesOpaquedIdx . unitEqIdx    $ iu,
                                     allClausesOpaquedIdx . nonUnitEqIdx $ iu
                                    ]),
                         ("At!N"  , allClausesOpaquedIdx . atNegNomIdx  $ iu),
                         ("AtP"   , allClausesOpaquedIdx . atPropIdx    $ iu),
                         ("At!P"  , allClausesOpaquedIdx . atNegPropIdx $ iu),
                         ("AtDiaN", allClausesOpaquedIdx . atDiaNomIdx  $ iu),
                         ("AtBoxF", allClausesOpaquedIdx . atBoxFIdx    $ iu)]

keys :: InUseIdx cmp f k -> [(NomSymbol cmp, k)]
keys  idx = [(i,k) | (i,m) <- Map.toList (asMap idx), k <- Map.keys m]

showPretty :: IsOrdering cmp => InUseClauseSet cmp -> String
showPretty iu = unlines . concat $ [["InUse: {"],
                                    map (uncurry showF) (allClausesByFamily iu),
                                    ["}"]
                                   ]
    where showF _  []    = ""
          showF f [c]    = concat  ["    ", f, ": { ", FC.showPretty c, "}\n"] 
          showF f (c:cs) = unlines . concat $ [
                              [concat ["    ", f, ": { ", FC.showPretty c]],
                                       map ((indent ++) . FC.showPretty) cs,
                                       ["    }"]
                                    ]
          indent = "            "

-- ----------------------
-- QuickCheck stuff
-- ----------------------

instance IsOrdering cmp => Arbitrary (InUseClauseSet cmp) where
    arbitrary = sized $ \n ->
                  do cs <- replicateM n (simpleClause (n `div` 2))
                     return $ fromClauseList (filter isSimple cs)
        where simpleClause n = do c <- resize n arbitrary
                                  if isSimple c
                                    then (return c)
                                    else simpleClause n
              isSimple c = doCase c (defaultIs (const False)) {
                               atNom     = const True,
                               atNegNom  = const True,
                               atProp    = const True,
                               atNegProp = const True,
                               atDiamNom = const True,
                               atBoxF    = const True
                           }


    coarbitrary = coarbitrary . allClauses

fromClauseList :: IsOrdering cmp
               => [FullClause cmp (At Nom Opaque)]
               -> InUseClauseSet cmp
fromClauseList = foldl' (flip add) newSet

instance IsOrdering cmp => Eq (InUseClauseSet cmp) where
    iu == iu' = if map sort (toList iu) == map sort (toList iu')
                    then True
                    else trace (show (toList iu, toList iu')) False
        where toList x = [allClausesOpaquedIdx $ unitEqIdx      x,
                          allClausesOpaquedIdx $ nonUnitEqIdx   x,
                          allClausesOpaquedIdx $ atNegNomIdx    x,
                          allClausesOpaquedIdx $ atPropIdx      x,
                          allClausesOpaquedIdx $ atNegPropIdx   x,
                          allClausesOpaquedIdx $ atBoxFIdx      x,
                          allClausesOpaquedIdx $ atDiaNomIdx    x,
                          allClausesOpaquedIdx $ atDiaNomRevIdx x]

instance IsOrdering cmp => Show (InUseClauseSet cmp) where
    show iu = unlines [
                "IU {",
                "  unitEqIdx      = " ++ showIdx unitEqIdx      iu,
                "  nonUnitEqIdx   = " ++ showIdx nonUnitEqIdx   iu,
                "  atNegNomIdx    = " ++ showIdx atNegNomIdx    iu,
                "  atPropIdx      = " ++ showIdx atPropIdx      iu,
                "  atNegPropIdx   = " ++ showIdx atNegPropIdx   iu,
                "  atBoxFIdx      = " ++ showIdx atBoxFIdx      iu,
                "  atDiaNomIdx    = " ++ showIdx atDiaNomIdx    iu,
                "  atDiaNomRevIdx = " ++ showIdx atDiaNomRevIdx iu,
                "}"
               ]
              where showIdx idx = show . allClausesIdx . idx

instance IsOrdering cmp => Read (InUseClauseSet cmp) where
    readPrec =
        do str "IU {"
           unit_eqs     <- readIdx "unitEqIdx"
           non_unit_eqs <- readIdx "nonUnitEqIdx"
           neqs         <- readIdx "atNegNomIdx"
           props        <- readIdx "atPropIdx"
           negProps     <- readIdx "atNegPropIdx"
           boxes        <- readIdx "atBoxFIdx"
           rels         <- readIdx "atDiaNomIdx"
           relsInv      <- readIdx "atDiaNomRevIdx"
           str "}"
           return . fromClauseList $ concat [unit_eqs,
                                             non_unit_eqs,
                                             neqs,
                                             props,
                                             negProps,
                                             boxes,
                                             nub (rels ++ relsInv)]
      where readIdx s = do str s; str "="; r <- readPrec; return r
            str     s = lift (skipSpaces >> string s >> skipSpaces)

prop_readShow :: InUseClauseSet Adm4Test -> Bool
prop_readShow iu = iu == (read . show $ iu)

prop_unitEqs :: InUseClauseSet Adm4Test -> Bool
prop_unitEqs iu = all (\c -> size c == 1) (allClausesIdx $ unitEqIdx    iu) &&
                  all (\c -> size c  > 1) (allClausesIdx $ nonUnitEqIdx iu)

prop_relsAndInvs :: InUseClauseSet Adm4Test -> Bool
prop_relsAndInvs iu = all (match atDiaNomRevIdx) (cls atDiaNomIdx) &&
                      all (match atDiaNomIdx)    (cls atDiaNomRevIdx)
    where match idx c
            | hasInv (relSym . subf $ distFormula c) = c `elem` (cls idx)
            | otherwise                        = not $ c `elem` (cls idx)
          cls idx = allClausesIdx (idx iu)

unit_tests :: UnitTest
unit_tests = [
    ("read/show - InUseClauseSet",  runTest prop_readShow),
    ("unit eqs where they belong",  runTest prop_unitEqs),
    ("atDiaNomRevIdx has inverses", runTest prop_relsAndInvs)
  ]
