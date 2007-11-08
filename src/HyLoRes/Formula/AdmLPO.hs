{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Formula.AdmLPO ( AdmLPO, unit_tests )

where

import Test.QuickCheck ( Property )
import HyLo.Test       ( UnitTest, runTest )

import qualified HyLo.Formula as F

import HyLoRes.Formula ( Formula, AtFormula, Diam, Box, Nom, Opaque,
                         Symbols(..),
                         VarSymbol(..), PropSymbol(..), RelSymbol(..),
                         IsOrdering(..),
                         unNNF )

import HyLoRes.Util.Term ( Term(..), sym, subT, asTerm )
import HyLoRes.Util.LPO  ( lpo_5 )

import HyLoRes.Util.Ordering ( metap_trichotomy,
                               metap_irreflexive,
                               metap_antisymmetric,
                               metap_transitive )

import HyLoRes.AdmOrdering ( IsAdmOrdering,
                             metap_A2, metap_A3, metap_A4, metap_A5 )

data AdmLPO

instance IsAdmOrdering AdmLPO

instance IsOrdering AdmLPO where
    compareV (Var x) (Var y) = compare x y

    compareP (Prop p) (Prop q) = compare p q

    compareR (Rel r)    (Rel s)    = compare r s
    compareR (Rel _)    (RelInv _) = LT
    compareR (Rel    _)  Univ      = GT
    compareR (RelInv _) (Rel _)    = GT
    compareR (RelInv r) (RelInv s) = compare r s
    compareR (RelInv _)  Univ      = GT
    compareR  Univ       Univ      = EQ
    compareR  Univ       _         = LT

    compareF f1 f2 = case compareWeight (unNNF f1) (unNNF f2) of
                        EQ  -> (asLPOTerm f1) `lpo_5` (asLPOTerm f2)
                        neq -> neq

-- observe that when turning @_aF to a term structure,
-- the nominal (or var) must be the second argument
asLPOTerm :: Formula AdmLPO f -> Term (Symbols AdmLPO)
asLPOTerm = flipAts . asTerm

flipAts :: Term (Symbols AdmLPO) -> Term (Symbols AdmLPO)
flipAts (Term SymAt [i@(Term SymNom{} []), f]) = Term SymAt [flipAts f, i]
flipAts (Term SymAt [x@(Term SymVar{} []), f]) = Term SymAt [flipAts f, x]
flipAts t                                      = Term (sym t) $
                                                     map flipAts (subT t)

compareWeight :: F.Formula nom prop rel var
              -> F.Formula nom prop rel var
              -> Ordering
compareWeight f1 f2 = compareSumFrom 0 (listOfWeights f1) 0 (listOfWeights f2)
    where compareSumFrom n  []    m  []    = compare n m
          compareSumFrom n  []    m (y:ys)
                               | n < m     =  LT
                               | otherwise = compareSumFrom   n   [] (m+y) ys
          compareSumFrom n (x:xs) m  []
                               | n > m     = GT
                               | otherwise = compareSumFrom (n+x) xs   m   []
          compareSumFrom n (x:xs) m (y:ys) = compareSumFrom (n+x) xs (m+y) ys

listOfWeights :: F.Formula nom prop rel var -> [Int]
listOfWeights (F.Prop  _)        = [3]
listOfWeights (F.Top)            = [1]
listOfWeights (F.Nom   _)        = [1]
listOfWeights (F.SVar  _)        = [1]
listOfWeights (F.Neg (F.Prop _)) = [4]
listOfWeights (F.Neg  _)         = [2]
listOfWeights (f1 F.:&: f2)      = 1:concat [listOfWeights f1, listOfWeights f2]
listOfWeights (f1 F.:|: f2)      = 1:concat [listOfWeights f1, listOfWeights f2]
listOfWeights (F.At _ f)         = 2:listOfWeights f
listOfWeights (F.Atv _ f)        = 2:listOfWeights f
listOfWeights (F.Down _ f)       = 2:listOfWeights f
listOfWeights (F.Box  _ f)       = 2:listOfWeights f
listOfWeights (F.Diam _ f)       = 2:listOfWeights f
listOfWeights _                  = error "listOfWeights: unexpected symbol"


instance Ord (Symbols AdmLPO) where
    -- This is the precedence used in LPO:
    -- @ > - > ^ > v > down > [] > Pi > <> > Rj > Xk > T > Nl
    compare (SymConj n) (SymConj m) = compare n m
    compare (SymDisj n) (SymDisj m) = compare n m
    compare (SymProp p) (SymProp q) = compare p q
    compare (SymRel  r) (SymRel  s) = compare r s
    compare (SymVar  x) (SymVar  y) = compare x y
    compare (SymNom  i)  (SymNom j) = compare i j
    compare  s           t          = compare (toInt s) (toInt t)
        where toInt :: Symbols AdmLPO -> Int
              toInt SymAt     = 12
              toInt SymNeg    = 11
              toInt SymConj{} = 10
              toInt SymDisj{} =  9
              toInt SymDown   =  8
              toInt SymBox    =  7
              toInt SymProp{} =  6
              toInt SymDia    =  5
              toInt SymRel{}  =  4
              toInt SymVar{}  =  3
              toInt SymTop    =  2
              toInt SymNom{}  =  1



-- ---------------------------------------------
-- QuickCheck stuff
-- ---------------------------------------------

prop_trichotomy :: Formula AdmLPO Opaque -> Formula AdmLPO Opaque -> Bool
prop_trichotomy = metap_trichotomy compareF

prop_irreflexive :: Formula AdmLPO Opaque -> Bool
prop_irreflexive = metap_irreflexive compareF

prop_antisymmetric :: Formula AdmLPO Opaque -> Formula AdmLPO Opaque -> Bool
prop_antisymmetric = metap_antisymmetric compareF

prop_transitive :: Formula AdmLPO Opaque
                -> Formula AdmLPO Opaque
                -> Formula AdmLPO Opaque
                -> Property
prop_transitive = metap_transitive compareF

-- subformula property is untested
-- rewrite ordering is untested

prop_admord_A2 :: AtFormula AdmLPO -> Bool
prop_admord_A2 = metap_A2

prop_admord_A3 :: AtFormula AdmLPO -> AtFormula AdmLPO -> Bool
prop_admord_A3 = metap_A3

prop_admord_A4 :: Formula AdmLPO (Diam Nom) -> Property
prop_admord_A4 = metap_A4

prop_admord_A5 :: Formula AdmLPO (Box Nom) -> Formula AdmLPO (Diam Nom) -> Bool
prop_admord_A5 = metap_A5

unit_tests :: UnitTest
unit_tests = [
    ("trichotomy",    runTest prop_trichotomy),
    ("irreflexive",   runTest prop_irreflexive),
    ("antisymmetric", runTest prop_antisymmetric),
    ("transitive",    runTest prop_transitive),
    ("adm ord A2",    runTest prop_admord_A2),
    ("adm ord A3",    runTest prop_admord_A3),
    ("adm ord A4",    runTest prop_admord_A4),
    ("adm ord A5",    runTest prop_admord_A5)
  ]
