{-# OPTIONS_GHC -fglasgow-exts -fallow-undecidable-instances #-}
----------------------------------------------------
--                                                --
-- HyLoRes.Clause.FullClause.hs:                  --
-- Clauses with access to maximum formula in      --
-- O(1), where the selection function was applied --
-- and with a clause identifier                   --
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

module HyLoRes.Clause.FullClause(FullClause, ClauseId, IFormula,
                                 makeFullClause, opaqueClause,
                                 clauseId, toIFormulaList,
                                 selectedFormula, distFormula, occurringNoms,
                                 splitAtDist,
                                 showPretty,
                                 --
                                 doCase, defaultIs, AtFormulaCases(..),
                                 --
                                 randomList,
                                 unit_tests)

where

import Test.QuickCheck ( Arbitrary(..), sized, elements, Gen )
import HyLo.Test       ( UnitTest, runTest )

import Data.List ( foldl' )
import Data.Maybe( fromMaybe, isJust )

import Data.Set ( Set )

import Text.Read                    ( Read(..), get, lift, (+++) )
import Text.ParserCombinators.ReadP ( char, string, (<++) )

import Control.Monad ( liftM2, guard)
import Control.Applicative ( (<$>) )

import HyLoRes.Util( compareUsing, showListWith )

import HyLoRes.Formula( Formula, IsOrdering, At, Nom, Box, Opaque,
                        NomSymbol, PropSymbol, RelSymbol, VarSymbol,
                        onSubf, opaque,
                        AtFormulaCases(..), defaultIs )
import qualified HyLoRes.Formula as F ( doCase )

import HyLoRes.Formula.NF ( AtFormulaNF, nf, fromNF )

import HyLoRes.Clause ( Clause(..) )
import HyLoRes.Clause.BasicClause ( BasicClause,
                                    delete, fromList, singletonClause )

import HyLoRes.Clause.SelFunction( SelFunc, isSelectable, nil, fromSelFuncString )

import HyLoRes.Formula.Rep ( IFormula, FormRep, getIndex, insertInRep, emptyFR )

import HyLoRes.Test.AdmOrdering ( Adm4Test )

import HyLo.Signature ( HasSignature(..), HasVariables(..), nomSymbols )
import HyLo.Model     ( ModelsRel(..) )

data FullClause cmp dist = FullClause {clauseId       :: ClauseId,
                                       distFormula    :: Formula cmp dist,
                                       wasSelected    :: Bool,
                                       restOfClause   :: BasicClause cmp,
                                       toBasicClause  :: BasicClause cmp,
                                       occurringNoms  :: Set (NomSymbol cmp),
                                       toIFormulaList :: [IFormula]}

newtype ClauseId = ClauseId Int deriving(Eq, Ord, Num, Enum, Arbitrary)

instance Show ClauseId where
    showsPrec _ (ClauseId i) = showChar 'C' . shows i

instance Read ClauseId where
    readPrec = do 'C' <- get; ClauseId <$> readPrec

instance IsOrdering cmp => Eq (FullClause cmp dist) where
    c1 == c2 = (toBasicClause c1) == (toBasicClause c2)

instance IsOrdering cmp => Ord (FullClause cmp dist) where
    compare = compareUsing toBasicClause

instance IsOrdering cmp => Show (FullClause cmp (At Nom f)) where
    showsPrec _ = showsFC True . opaqueClause

showPretty :: IsOrdering cmp => FullClause cmp (At Nom f) -> String
showPretty cl = showsFC False (opaqueClause cl) []

showsFC :: IsOrdering cmp => Bool -> FullClause cmp (At Nom Opaque) -> ShowS
showsFC includeIFormulas cl = shows (clauseId cl) . showString ": " .
                              showListWith showF (showChar '{')
                                                 (toAscFormulaList cl)
                                                 (showChar '}') .
                              if includeIFormulas
                                then showChar '-' . shows (toIFormulaList cl)
                                else id
    where showF    f = shows f . maxDecor f . if wasSelected cl
                                                then selDecor f
                                                else id
          maxDecor f = if f == max_f then showChar '+' else id
          selDecor f = if (fromNF f) == distFormula cl then showChar '*' else id
          max_f      = maxFormula cl

instance IsOrdering cmp => Read (FullClause cmp (At Nom Opaque)) where
    readPrec =
        do clId <- readPrec
           lift (string ": ")
           '{' <- get
           deco_fs <- sepBy1 decoForm (lift $ string ", ")
           --
           (dist,wasSel):_ <- return $ [(f,True)  | (f,_,True) <- deco_fs] ++
                                       [(f,False) | (f,True,_) <- deco_fs]
           --
           '}' <- get
           '-' <- get
           ifs <- readPrec
           --
           let res = FullClause{
                       clauseId       = clId,
                       distFormula    = dist,
                       wasSelected    = wasSel,
                       restOfClause   = delete (distFormula   res)
                                               (toBasicClause res),
                       toBasicClause  = fromList $ [f | (f,_,_) <- deco_fs],
                       occurringNoms  = nomSymbols $ getSignature res,
                       toIFormulaList = ifs}
           return res
      --
      where sepBy1 p sep = liftM2 (:) p (many (sep >> p))
            many   p     = return [] +++ many1 p
            many1  p     = liftM2 (:) p (many p)
            --
            decoForm = do f <- readPrec
                          isMax <- lift $ (do char '+'; return True) <++
                                          (return False)
                          isSel <- lift $ (do char '*'; return True) <++
                                          (return False)
                          return (f, isMax, isSel)


instance IsOrdering cmp => Clause (FullClause cmp dist) cmp where
    isEmpty          = isEmpty . toBasicClause
    size             = size . toBasicClause

    contains         = contains . toBasicClause
    c `subset` c'    = (toBasicClause c) `subset` (toBasicClause c')
    c `subsetEq` c'  = (toBasicClause c) `subsetEq` (toBasicClause c')

    maxFormula       = maxFormula . toBasicClause

    toFormulaList    = toFormulaList . toBasicClause
    toAscFormulaList = toAscFormulaList . toBasicClause

instance IsOrdering cmp
      => HasSignature (FullClause cmp f) (NomSymbol  cmp)
                                         (PropSymbol cmp)
                                         (RelSymbol  cmp) where
    getSignature = getSignature . toBasicClause

instance IsOrdering cmp => HasVariables (FullClause cmp f) (VarSymbol cmp) where
    getVariables = getVariables. toBasicClause

instance (IsOrdering cmp, ModelsRel m (BasicClause cmp) (NomSymbol  cmp)
                                                        (PropSymbol cmp)
                                                        (RelSymbol  cmp)
                                                        (VarSymbol  cmp))
      => ModelsRel m (FullClause cmp f) (NomSymbol cmp)
                                        (PropSymbol cmp)
                                        (RelSymbol  cmp)
                                        (VarSymbol  cmp) where
    m |= cl = m |= toBasicClause cl

makeFullClause :: IsOrdering cmp => FormRep cmp
                                 -> SelFunc cmp
                                 -> ClauseId
                                 -> BasicClause cmp
                                 -> FullClause cmp (At Nom Opaque)
makeFullClause fr sf clId cl = FullClause{
                                 clauseId       = clId,
                                 distFormula    = dist_f,
                                 wasSelected    = isJust selected,
                                 restOfClause   = delete dist_f cl,
                                 toBasicClause  = cl,
                                 occurringNoms  = nomSymbols $ getSignature cl,
                                 toIFormulaList = map (getIndex fr . fromNF)
                                                      (toFormulaList cl)}
    where selected = selectFormula sf cl
          dist_f   = fromNF $ fromMaybe (maxFormula cl) selected

selectFormula :: IsOrdering cmp
              => SelFunc cmp
              -> BasicClause cmp
              -> Maybe (AtFormulaNF cmp)
selectFormula selFun = selFun . filter isSelectable . toAscFormulaList

selectedFormula :: IsOrdering cmp
                => FullClause cmp (At Nom dist)
                -> Maybe (AtFormulaNF cmp)
selectedFormula cl = do guard (wasSelected cl); return (nf . distFormula $ cl)

opaqueClause :: FullClause cmp (At Nom f) -> FullClause cmp (At Nom Opaque)
opaqueClause cl = cl{distFormula = onSubf opaque (distFormula cl)}

doCase :: FullClause cmp (At Nom f) -> AtFormulaCases (FullClause cmp) r -> r
doCase cl cases = F.doCase (distFormula cl) Cases {
                    atTop     = \f -> atTop     cases cl{distFormula = f},
                    atProp    = \f -> atProp    cases cl{distFormula = f},
                    atNom     = \f -> atNom     cases cl{distFormula = f},
                    --
                    atNegTop  = \f -> atNegTop  cases cl{distFormula = f},
                    atNegProp = \f -> atNegProp cases cl{distFormula = f},
                    atNegNom  = \f -> atNegNom  cases cl{distFormula = f},
                    --
                    atConj    = \f -> atConj    cases cl{distFormula = f},
                    atDisj    = \f -> atDisj    cases cl{distFormula = f},
                    --
                    atDiamNom = \f -> atDiamNom cases cl{distFormula = f},
                    atDiamF   = \f -> atDiamF   cases cl{distFormula = f},
                    atBoxF    = \f -> atBoxF    cases cl{distFormula = f},
                    --
                    atDownF   = \f -> atDownF   cases cl{distFormula = f}
                    }

splitAtDist :: FullClause cmp t -> (Formula cmp t, BasicClause cmp)
splitAtDist cl = (distFormula cl, restOfClause cl)


-----------------------------------------------------
-- Random List Generator
-----------------------------------------------------

randomList :: Int ->  Gen ([FullClause Adm4Test (At Nom Opaque)])
randomList size = do
                   
                   let fr = emptyFR
                   let sf = fromSelFuncString $ "dboan"
                   l <- createList 0 size fr sf  []
                   return $ l

                    where createList counter s formRep selFunc list = 
                                        if counter == s 
                                            then return $ list
                                            else do aBasicClause <- arbitrary
                                                    let clId = ClauseId counter
                                                    let loadFR   =  foldl' (\r f -> insertInRep r (fromNF f)) formRep
                                                    if not . isEmpty $ aBasicClause
                                                       then do
                                                              let fr' = (loadFR $ toFormulaList aBasicClause)
                                                              let fcl = makeFullClause fr' selFunc clId aBasicClause
                                                              createList (counter+1) s fr' selFunc (fcl : list)
                                                       else createList counter s formRep selFunc list
                    
-----------------------------------------------------
-- QuickCheck stuff
-----------------------------------------------------

instance (Arbitrary (BasicClause cmp), IsOrdering cmp)
      => Arbitrary (FullClause cmp (At Nom Opaque)) where
    arbitrary =
        do aBasicClause <- arbitrary
           clId         <- arbitrary
           raw_idx      <- arbitrary
           sf           <- elements [
                                     nil,
                                     \fs -> do guard (not . null $ fs)
                                               let idx = raw_idx `mod` length fs
                                               return $ fs !! idx
                                    ]
           let loadFR   =  foldl' (\r f -> insertInRep r (fromNF f)) emptyFR
           if not . isEmpty $ aBasicClause
             then return $ makeFullClause (loadFR $ toFormulaList aBasicClause)
                                          sf
                                          clId
                                          aBasicClause
             else sized $ \s ->
               if s > 0
                 then arbitrary
                 else do f      <- arbitrary
                         let _  = f :: Formula cmp (At Nom (Box Opaque))
                         let f' = onSubf opaque f
                         return $ makeFullClause (insertInRep emptyFR f')
                                                  sf
                                                  clId
                                                  (singletonClause f')
    --
    coarbitrary = coarbitrary . toFormulaList

prop_read_ClauseId :: ClauseId -> Bool
prop_read_ClauseId cId = cId == (read . show $ cId)

prop_read_FullClause :: FullClause Adm4Test (At Nom Opaque) -> Bool
prop_read_FullClause cl = cl == (read . show $ cl)

prop_selIsSelectable :: FullClause Adm4Test (At Nom Opaque) -> Bool
prop_selIsSelectable cl = fromMaybe True (isSelectable <$> selectedFormula cl)

unit_tests :: UnitTest
unit_tests = [
    ("read/show - ClauseId",           runTest prop_read_ClauseId),
    ("read/show - FullClause",         runTest prop_read_FullClause),
    ("selected formula is selectable", runTest prop_selIsSelectable)
  ]
