{-# OPTIONS_GHC -fglasgow-exts -fallow-undecidable-instances #-}
module HyLoRes.Formula.NF( AtFormulaNF, fromNF, nf,
                           --
                           unit_tests )

where

import Test.QuickCheck ( Arbitrary(..), Gen )
import HyLo.Test       ( UnitTest, runTest )

import Text.Read ( Read(readPrec) )

import HyLo.Signature ( HasSignature (..), HasVariables(..) )
import HyLo.Model     ( ModelsRel(..) )

import HyLoRes.Formula ( Formula, At, Nom, Neg, Opaque,
                         NomSymbol, PropSymbol, RelSymbol, VarSymbol,
                         onSubf, opaque, at, nom , neg, flatten,
                         doCase, defaultIs, AtFormulaCases(..),
                         IsOrdering, HsOrd )

newtype AtFormulaNF cmp = NF{fromNF :: Formula cmp (At Nom Opaque)}

nf :: IsOrdering cmp => Formula cmp (At Nom f) -> AtFormulaNF cmp
nf at_f = doCase at_f (defaultIs (NF . mkAtOpaque)){
                          atNom    = NF . mkAtOpaque . normalizeEq,
                          atNegNom = NF . mkAtOpaque . normalizeNeq
                      }

mkAtOpaque :: Formula cmp (At Nom f) -> Formula cmp (At Nom Opaque)
mkAtOpaque = onSubf opaque

normalizeEq :: IsOrdering cmp
            => Formula cmp (At Nom Nom)
            -> Formula cmp (At Nom Nom)
normalizeEq f = if i > j then f else at j (nom i)
    where (i,j) = flatten f

normalizeNeq :: IsOrdering cmp
             => Formula cmp (At Nom (Neg Nom))
             -> Formula cmp (At Nom (Neg Nom))
normalizeNeq f = if i > j then f else at j (neg $ nom i)
    where (i,j) = flatten f


instance Show (AtFormulaNF cmp) where
    show = show . fromNF

instance Read (AtFormulaNF cmp) where
    readPrec = do f <- readPrec; return (NF f)

instance IsOrdering cmp => Eq (AtFormulaNF cmp) where
    NF a == NF b = a == b

instance IsOrdering cmp => Ord (AtFormulaNF cmp) where
    compare (NF a) (NF b) = compare a b

instance IsOrdering cmp
      => HasSignature (AtFormulaNF cmp) (NomSymbol  cmp)
                                        (PropSymbol cmp)
                                        (RelSymbol  cmp) where
    getSignature (NF f) = getSignature f

instance IsOrdering cmp => HasVariables (AtFormulaNF cmp) (VarSymbol cmp) where
    getVariables (NF f) = getVariables f

instance (ModelsRel m (Formula cmp (At Nom Opaque)) (NomSymbol  cmp)
                                                    (PropSymbol cmp)
                                                    (RelSymbol  cmp)
                                                    (VarSymbol  cmp))
      => ModelsRel m (AtFormulaNF cmp) (NomSymbol cmp)
                                       (PropSymbol cmp)
                                       (RelSymbol  cmp)
                                       (VarSymbol  cmp) where
    m |= (NF f) = m |= f


-- ---------------------------
-- QuickCheck stuff
-- ---------------------------

instance IsOrdering cmp => Arbitrary (AtFormulaNF cmp) where
    arbitrary = do f <- arbitrary :: Gen (Formula cmp (At Nom Opaque))
--                   let _ = f :: Formula cmp (At Nom Opaque)
                   return $ nf f
    coarbitrary = coarbitrary . fromNF

prop_orient_eq :: NomSymbol HsOrd -> NomSymbol HsOrd -> Bool
prop_orient_eq i j  = doCase f (defaultIs undefined){
                                   atNom = uncurry (>=) . flatten
                               }
    where f = fromNF . nf $ at i (nom j)

prop_orient_neq :: NomSymbol HsOrd -> NomSymbol HsOrd -> Bool
prop_orient_neq i j = doCase f (defaultIs undefined){
                                   atNegNom = uncurry (>=) . flatten
                               }
    where f = fromNF . nf $ at i (neg $ nom j)

unit_tests :: UnitTest
unit_tests = [
    ("eqs are oriented",  runTest prop_orient_eq),
    ("neqs are oriented", runTest prop_orient_neq)
  ]
