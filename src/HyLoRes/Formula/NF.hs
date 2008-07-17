{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Formula.NF( AtFormulaNF, fromNF, nf,
                           --
                           unit_tests )

where

import Test.QuickCheck ( Arbitrary(..), Gen )
import HyLo.Test       ( UnitTest, runTest )

import Text.Read ( Read(readPrec) )

import HyLo.Signature ( HasSignature (..), HasVariables(..) )
import HyLo.Model     ( ModelsRel(..), Model, Valuation )

import HyLo.Formula.NNF.TypeLevel ( Spec(..) )

import HyLoRes.Formula ( Formula, At, Nom, Neg, Opaque,
                         NomSym, PropSym, RelSym, VarSym,
                         onSubf, opaque, at, nom , neg, flatten,
--                         doCase, defaultIs, AtFormulaCases(..),
                         specialize )

newtype AtFormulaNF = NF{fromNF :: Formula (At Nom Opaque)} deriving (Eq, Ord)

nf :: Formula (At Nom f) -> AtFormulaNF
nf at_f = case specialize at_f of
              AtTop f     -> (NF . mkAtOpaque) f
              AtProp f    -> (NF . mkAtOpaque) f
              AtNom f     -> (NF . mkAtOpaque . normalizeEq) f
              --
              AtNegTop f  -> (NF . mkAtOpaque) f
              AtNegProp f -> (NF . mkAtOpaque) f
              AtNegNom f  -> (NF . mkAtOpaque . normalizeNeq) f
              --
              AtDisj f    -> (NF . mkAtOpaque) f
              AtConj f    -> (NF . mkAtOpaque) f
              --
              AtDiamNom f -> (NF . mkAtOpaque) f
              AtDiamF f   -> (NF . mkAtOpaque) f
              AtBoxF f    -> (NF . mkAtOpaque) f
              --
              AtDownF f   -> (NF . mkAtOpaque) f
{-
doCase at_f (defaultIs (NF . mkAtOpaque)){
                          atNom    = NF . mkAtOpaque . normalizeEq,
                          atNegNom = NF . mkAtOpaque . normalizeNeq
                      }
-}
mkAtOpaque :: Formula (At Nom f) -> Formula (At Nom Opaque)
mkAtOpaque = onSubf opaque

normalizeEq :: Formula (At Nom Nom) -> Formula (At Nom Nom)
normalizeEq f = if i > j then f else at j (nom i)
    where (i,j) = flatten f

normalizeNeq :: Formula (At Nom (Neg Nom)) -> Formula (At Nom (Neg Nom))
normalizeNeq f = if i > j then f else at j (neg $ nom i)
    where (i,j) = flatten f


instance Show AtFormulaNF where
    show = show . fromNF

instance Read AtFormulaNF where
    readPrec = do f <- readPrec; return (NF f)

instance HasSignature AtFormulaNF NomSym PropSym RelSym where
    getSignature (NF f) = getSignature f

instance HasVariables AtFormulaNF VarSym where
    getVariables (NF f) = getVariables f

instance Ord w
      => ModelsRel (Model w NomSym PropSym RelSym, Valuation VarSym w)
                   AtFormulaNF NomSym PropSym RelSym VarSym where
    (m,g) |= (NF f) = (m,g) |= f

-- ---------------------------
-- QuickCheck stuff
-- ---------------------------

instance Arbitrary AtFormulaNF where
    arbitrary = do f <- arbitrary :: Gen (Formula (At Nom Opaque))
                   return $ nf f
    coarbitrary = coarbitrary . fromNF

prop_orient_eq :: NomSym -> NomSym -> Bool
prop_orient_eq i j = case specialize f of
                         AtNom f' -> (uncurry (>=) . flatten) f'
                         _        -> undefined
{-
doCase f (defaultIs undefined){
                                   atNom = uncurry (>=) . flatten
                               }
-}
                    where f = fromNF . nf $ at i (nom j)

prop_orient_neq :: NomSym -> NomSym -> Bool
prop_orient_neq i j = case specialize f of
                          AtNegNom f' -> (uncurry (>=) . flatten) f'
                          _           -> undefined
{-
doCase f (defaultIs undefined){
                                   atNegNom = uncurry (>=) . flatten
                               }
-}
                      where f = fromNF . nf $ at i (neg $ nom j)

unit_tests :: UnitTest
unit_tests = [
    ("eqs are oriented",  runTest prop_orient_eq),
    ("neqs are oriented", runTest prop_orient_neq)
  ]
