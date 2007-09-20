module HyLoRes.AdmOrdering(IsAdmOrdering,
                           --
                           metap_A2,
                           metap_A3,
                           metap_A4,
                           metap_A5)

where

import Test.QuickCheck hiding (label)

import HyLoRes.Formula ( AtFormula, Formula, Opaque, Diam, Box, Nom,
                         IsOrdering(..),
                         doCase, defaultIs, label, subf, atNom, unNNF )

import qualified HyLo.Formula as F

class IsOrdering cmp => IsAdmOrdering cmp

-- ====================================
--      QuickCheck meta properties
-- ====================================

metap_A2 :: IsAdmOrdering cmp => AtFormula cmp -> Bool
metap_A2 = flip doCase (defaultIs $ \f -> compareF (subf f) (label f) == GT){
                               atNom = const True
                          }

metap_A3 :: IsAdmOrdering cmp => AtFormula cmp -> AtFormula cmp -> Bool
metap_A3 f1 f2 = case compareF (subf f1) (subf f2) of
                        EQ  -> True
                        neq -> neq == compareF f1 f2

metap_A4 :: IsAdmOrdering cmp => Formula cmp (Diam Nom) -> Property
metap_A4 dn = forAll containing_box_nom $ \f -> compareF f dn == GT


containing_box_nom :: IsAdmOrdering cmp => Gen (Formula cmp Opaque)
containing_box_nom = try_size (100 :: Int)
    where try_size t = do f <- arbitrary
                          if contains_box_nom (unNNF f)
                              then return f
                              else if (t == 0)
                                  then sized $ \s -> resize (s+1) (try_size 100)
                                  else try_size (t-1)
          contains_box_nom (F.Box _ (F.Nom _)) = True
          contains_box_nom other               = F.composeFold False
                                                               (||)
                                                               contains_box_nom
                                                               other

metap_A5 :: IsAdmOrdering cmp
            => Formula cmp (Box Nom)
            -> Formula cmp (Diam Nom)
            -> Bool
metap_A5 f1 f2 = compareF f1 f2 == GT
