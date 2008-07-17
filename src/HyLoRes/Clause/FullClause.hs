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
--                                 doCase, defaultIs, AtFormulaCases(..),
                                 specialize,
                                 --
                                 randomList,
                                 unit_tests)

where

import Test.QuickCheck ( Arbitrary(..), sized, elements, Gen )
import HyLo.Test       ( UnitTest, runTest )

import Data.List  ( foldl' )
import Data.Maybe ( fromMaybe, isJust )

import Data.Set ( Set )

import Text.Read                    ( Read(..), get, lift, (+++) )
import Text.ParserCombinators.ReadP ( char, string, (<++) )

import Control.Monad       ( liftM2, guard)
import Control.Applicative ( (<$>) )

import HyLoRes.Util ( compareUsing, showListWith )

import HyLoRes.Formula ( Formula, At, Nom, Box, Opaque,
                         NomSym, PropSym, RelSym, VarSym,
                         onSubf, opaque,
--                         AtFormulaCases(..), defaultIs,
                         specialize )
import qualified HyLoRes.Formula as F

import HyLoRes.Formula.NF ( AtFormulaNF, nf, fromNF )

import HyLoRes.Clause ( Clause(..) )
import HyLoRes.Clause.BasicClause ( BasicClause,
                                    delete, fromList, singletonClause )

import HyLoRes.Clause.SelFunction ( SelFunc,
                                    isSelectable, nil, fromSelFuncString )

import HyLoRes.Formula.Rep ( IFormula, FormRep )
import qualified HyLoRes.Formula.Rep as FR

import HyLo.Signature ( HasSignature(..), HasVariables(..), nomSymbols )
import HyLo.Model     ( ModelsRel(..), Model, Valuation )

import HyLo.Formula.NNF.TypeLevel ( Specializable(..), Spec(..) )

data FullClause dist = FullClause {clauseId       :: ClauseId,
                                   distFormula    :: Formula dist,
                                   wasSelected    :: Bool,
                                   restOfClause   :: BasicClause,
                                   toBasicClause  :: BasicClause,
                                   occurringNoms  :: Set NomSym,
                                   toIFormulaList :: [IFormula]}

newtype ClauseId = ClauseId Int deriving(Eq, Ord, Num, Enum, Arbitrary)

instance Specializable FullClause where
  specialize cl =
    case specialize (distFormula cl) of
        AtTop     f' -> AtTop     cl{distFormula = f'}
        AtProp    f' -> AtProp    cl{distFormula = f'}
        AtNom     f' -> AtNom     cl{distFormula = f'}
        --
        AtNegTop  f' -> AtNegTop  cl{distFormula = f'}
        AtNegProp f' -> AtNegProp cl{distFormula = f'}
        AtNegNom  f' -> AtNegNom  cl{distFormula = f'}
        --
        AtDisj    f' -> AtDisj    cl{distFormula = f'}
        AtConj    f' -> AtConj    cl{distFormula = f'}
        --
        AtDiamNom f' -> AtDiamNom cl{distFormula = f'}
        AtDiamF   f' -> AtDiamF   cl{distFormula = f'}
        AtBoxF    f' -> AtBoxF    cl{distFormula = f'}
        --
        AtDownF   f' -> AtDownF   cl{distFormula = f'}

instance Show ClauseId where
    showsPrec _ (ClauseId i) = showChar 'C' . shows i

instance Read ClauseId where
    readPrec = do 'C' <- get; ClauseId <$> readPrec

instance Eq (FullClause dist) where
    c1 == c2 = (toBasicClause c1) == (toBasicClause c2)

instance Ord (FullClause dist) where
    compare = compareUsing toBasicClause

instance Show (FullClause (At Nom f)) where
    showsPrec _ = showsFC True . opaqueClause

showPretty :: FullClause (At Nom f) -> String
showPretty cl = showsFC False (opaqueClause cl) []

showsFC :: Bool -> FullClause (At Nom Opaque) -> ShowS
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

instance Read (FullClause (At Nom Opaque)) where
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


instance Clause (FullClause dist) where
    isEmpty          = isEmpty . toBasicClause
    size             = size . toBasicClause

    contains         = contains . toBasicClause
    c `subset` c'    = (toBasicClause c) `subset` (toBasicClause c')
    c `subsetEq` c'  = (toBasicClause c) `subsetEq` (toBasicClause c')

    maxFormula       = maxFormula . toBasicClause

    toFormulaList    = toFormulaList . toBasicClause
    toAscFormulaList = toAscFormulaList . toBasicClause

instance HasSignature (FullClause f) NomSym PropSym RelSym where
    getSignature = getSignature . toBasicClause

instance HasVariables (FullClause f) VarSym where
    getVariables = getVariables. toBasicClause

instance Ord w
      => ModelsRel (Model w NomSym PropSym RelSym, Valuation VarSym w)
                   (FullClause f) NomSym PropSym RelSym VarSym where
    (m,g) |= cl = (m,g) |= toBasicClause cl

makeFullClause :: FormRep
               -> SelFunc
               -> ClauseId
               -> BasicClause
               -> FullClause (At Nom Opaque)
makeFullClause fr sf clId cl = FullClause{
                                 clauseId       = clId,
                                 distFormula    = dist_f,
                                 wasSelected    = isJust selected,
                                 restOfClause   = delete dist_f cl,
                                 toBasicClause  = cl,
                                 occurringNoms  = nomSymbols $ getSignature cl,
                                 toIFormulaList = map (FR.getIndex fr . fromNF)
                                                      (toFormulaList cl)}
    where selected = selectFormula sf cl
          dist_f   = fromNF $ fromMaybe (maxFormula cl) selected

selectFormula :: SelFunc -> BasicClause -> Maybe AtFormulaNF
selectFormula selFun = selFun . filter isSelectable . toAscFormulaList

selectedFormula :: FullClause (At Nom dist) -> Maybe AtFormulaNF
selectedFormula cl = do guard (wasSelected cl); return (nf . distFormula $ cl)

opaqueClause :: FullClause (At Nom f) -> FullClause (At Nom Opaque)
opaqueClause cl = cl{distFormula = onSubf opaque (distFormula cl)}

{-
doCase :: FullClause (At Nom f) -> AtFormulaCases FullClause r -> r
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
-}

splitAtDist :: FullClause t -> (Formula t, BasicClause)
splitAtDist cl = (distFormula cl, restOfClause cl)


-----------------------------------------------------
-- Random List Generator
-----------------------------------------------------

randomList :: Int ->  Gen [FullClause (At Nom Opaque)]
randomList n = do let fr = FR.empty
                  let sf = fromSelFuncString $ "dboan"
                  l <- createList 0 n fr sf  []
                  return l
    where createList counter s formRep sf list =
              if counter == s
                then return list
                else do aBC <- arbitrary
                        let clId   = ClauseId counter
                        let loadFR = foldl' (\r f -> FR.insert r (fromNF f))
                                            formRep
                        if not . isEmpty $ aBC
                          then do let fr' = loadFR $ toFormulaList aBC
                                  let fcl = makeFullClause fr' sf clId aBC
                                  createList (counter+1) s fr' sf (fcl:list)
                          else createList counter s formRep sf list

-----------------------------------------------------
-- QuickCheck stuff
-----------------------------------------------------

instance Arbitrary (FullClause (At Nom Opaque)) where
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
           let loadFR   =  foldl' (\r f -> FR.insert r (fromNF f)) FR.empty
           if not . isEmpty $ aBasicClause
             then return $ makeFullClause (loadFR $ toFormulaList aBasicClause)
                                          sf
                                          clId
                                          aBasicClause
             else sized $ \s ->
               if s > 0
                 then arbitrary
                 else do f      <- arbitrary
                         let _  = f :: Formula (At Nom (Box Opaque))
                         let f' = onSubf opaque f
                         return $ makeFullClause (FR.insert FR.empty f')
                                                  sf
                                                  clId
                                                  (singletonClause f')
    --
    coarbitrary = coarbitrary . toFormulaList

prop_read_ClauseId :: ClauseId -> Bool
prop_read_ClauseId cId = cId == (read . show $ cId)

prop_read_FullClause :: FullClause (At Nom Opaque) -> Bool
prop_read_FullClause cl = cl == (read . show $ cl)

prop_selIsSelectable :: FullClause (At Nom Opaque) -> Bool
prop_selIsSelectable cl = fromMaybe True (isSelectable <$> selectedFormula cl)

unit_tests :: UnitTest
unit_tests = [
    ("read/show - ClauseId",           runTest prop_read_ClauseId),
    ("read/show - FullClause",         runTest prop_read_FullClause),
    ("selected formula is selectable", runTest prop_selIsSelectable)
  ]
