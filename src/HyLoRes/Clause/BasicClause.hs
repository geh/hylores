{-# OPTIONS_GHC -fglasgow-exts -fallow-undecidable-instances #-}
----------------------------------------------------
--                                                --
-- HyLoRes.Clause.BasicClause.hs:                 --
-- A clause formed of formulas with no            --
-- additional information nor optimized           --
-- operations                                     --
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
module HyLoRes.Clause.BasicClause(BasicClause,
                                  emptyClause, singletonClause,
                                  add, delete, union,
                                  fromList, mergeAllDiamonds,
                                  isTrivTaut,
                                  --
                                  unit_tests)

where

import Test.QuickCheck ( Arbitrary(..) )
import HyLo.Test       ( UnitTest, runTest )

import Control.Monad ( liftM )
import Control.Monad.Identity ( runIdentity )

import Data.List ( nub, nubBy )

import Data.Set ( Set )
import qualified Data.Set as Set ( empty, singleton, insert, delete, union,
                                   null, size,
                                   member, findMax,
                                   isProperSubsetOf, isSubsetOf,
                                   toList, toAscList, fromList, fromAscList )

import qualified Data.Map as Map ( elems )

import Text.Read( Read(readPrec) )

import HyLoRes.Util.Classify ( classifyListBy, criteria2 )

import HyLoRes.Formula ( Formula, At, Nom, Diam, Disj, Top, Opaque, IsOrdering,
                         NomSymbol, PropSymbol, RelSymbol, VarSymbol,
                         at, top, nom, inputNom, prop, neg, diamond, takeDisj,
                         opaque,
                         subf, onSubf, label, relSym,
                         doCase, AtFormulaCases(..), defaultIs )

import HyLoRes.Formula.NF ( AtFormulaNF, nf, fromNF )

import HyLoRes.Formula.Util ( isTrivTrue, isTrivFalse )

import HyLoRes.Clause ( Clause(..) )

import HyLoRes.Test.AdmOrdering ( Adm4Test )

import HyLo.Signature ( HasSignature(..), HasVariables(..),
                        emptySignature, merge )
import HyLo.Model     ( ModelsRel(..) )

data BasicClause cmp = TrivTaut
                     | BC (Set (AtFormulaNF cmp))
                     deriving Eq

tautSet :: IsOrdering cmp => Set (AtFormulaNF cmp)
tautSet = Set.singleton . nf $ at (inputNom 0) top

toFormulaSet :: IsOrdering cmp => BasicClause cmp -> Set (AtFormulaNF cmp)
toFormulaSet TrivTaut = tautSet
toFormulaSet (BC set) = set

isTrivTaut :: BasicClause cmp -> Bool
isTrivTaut TrivTaut = True
isTrivTaut _        = False

instance IsOrdering cmp => Clause (BasicClause cmp) cmp where
    isEmpty       = Set.null . toFormulaSet
    size          = Set.size . toFormulaSet

    contains c f  =  (nf f) `Set.member` (toFormulaSet c)
    subset   c c' = (toFormulaSet c) `Set.isProperSubsetOf` (toFormulaSet c')
    subsetEq c c' = (toFormulaSet c) `Set.isSubsetOf` (toFormulaSet c')

    maxFormula    = Set.findMax . toFormulaSet

    toFormulaList    = Set.toList    . toFormulaSet
    toAscFormulaList = Set.toAscList . toFormulaSet

instance IsOrdering cmp => Ord (BasicClause cmp) where
    compare c1 c2 = compareSortedLists (toAscFormulaList c1)
                                       (toAscFormulaList c2)
        where compareSortedLists  []     []    = EQ
              compareSortedLists  _      []    = GT
              compareSortedLists  []     _     = LT
              compareSortedLists (x:xs) (y:ys) = case compare x y of
                                                   LT -> LT
                                                   EQ -> compare xs ys
                                                   GT -> GT

instance IsOrdering cmp => Show (BasicClause cmp) where
    showsPrec _ = showList . toAscFormulaList

instance IsOrdering cmp => Read (BasicClause cmp) where
    readPrec = foldr addNF emptyClause `liftM` readPrec

instance IsOrdering cmp
      => HasSignature (BasicClause cmp) (NomSymbol  cmp)
                                        (PropSymbol cmp)
                                        (RelSymbol  cmp) where
    getSignature = foldr merge emptySignature . map getSignature . toFormulaList

instance IsOrdering cmp => HasVariables (BasicClause cmp) (VarSymbol cmp) where
    getVariables = foldr Set.union Set.empty . map getVariables . toFormulaList

instance (IsOrdering cmp, ModelsRel m (AtFormulaNF cmp) (NomSymbol  cmp)
                                                        (PropSymbol cmp)
                                                        (RelSymbol  cmp)
                                                        (VarSymbol  cmp))
      => ModelsRel m (BasicClause cmp) (NomSymbol  cmp)
                                       (PropSymbol cmp)
                                       (RelSymbol  cmp)
                                       (VarSymbol  cmp) where
    m |= cl = or [m |= f | f <- toFormulaList cl]


emptyClause :: BasicClause cmp
emptyClause   = BC Set.empty

{-
    Creates a singleton clause only if the formula is not trivially false
   (the empty clause is generated, otherwise)
-}
singletonClause :: IsOrdering cmp => Formula cmp (At Nom f) -> BasicClause cmp
singletonClause f
    | isTrivFalse f = emptyClause
    | isTrivTrue  f = TrivTaut
    | otherwise     = BC . Set.singleton $ (nf f)

{-
    Adds a formula to the clause, only if is not trivially false
-}
add :: IsOrdering cmp
    => Formula cmp (At Nom f)
    -> BasicClause cmp
    -> BasicClause cmp
add = addNF . nf

addNF :: IsOrdering cmp
      => AtFormulaNF cmp
      -> BasicClause cmp
      -> BasicClause cmp
addNF f c = case (isTrivFalse f',
                  isTrivTrue  f' || safeWouldMakeItTrivTrue f c) of
              (True,  _) -> c
              (_,  True) -> TrivTaut
              _          -> modifyFormulaSet (Set.insert f) c
    where f' = fromNF f

-- HUGE WARNING: One cannot discard clauses of the form {@ij, @i-j} U C
-- nor {@i<>Fj, @i[]-j} U C without compromising completeness!
-- This is because although they are tautologies, they are not neccesarily
-- tr-tautologies (i.e. tautologies after applying the tr function to their
-- formulas). See the completeness proof for the details, and/or take a look
-- at unsat/test35.frm for an eloquent example

safeWouldMakeItTrivTrue :: IsOrdering cmp
                        => AtFormulaNF cmp
                        -> BasicClause cmp
                        -> Bool
safeWouldMakeItTrivTrue _  TrivTaut = True
safeWouldMakeItTrivTrue f  c        = isSafe && c `contains` (neg $ fromNF f)
    where isSafe  = isSafeToTestTrivTrue (fromNF f)

isSafeToTestTrivTrue :: Formula cmp (At Nom Opaque) -> Bool
isSafeToTestTrivTrue f = doCase f (defaultIs (const True)){
                             atNom     = const False,
                             atNegNom  = const False,
                             atDiamNom = const False,
                             atBoxF    = \b -> not (isRel $ neg b)
                         }
    where isRel r = doCase r (defaultIs (const False)){
                        atDiamNom = const True
                    }


union :: IsOrdering cmp => BasicClause cmp -> BasicClause cmp -> BasicClause cmp
union c = foldr addNF c . toFormulaList

delete :: IsOrdering cmp
       => Formula cmp (At Nom f)
       -> BasicClause cmp
       -> BasicClause cmp
delete f TrivTaut = if TrivTaut `contains` f then emptyClause else TrivTaut
delete f clause   = modifyFormulaSet (Set.delete (nf f)) clause

fromList :: IsOrdering cmp => [Formula cmp (At Nom f)] -> BasicClause cmp
fromList = foldr add emptyClause

fromListNF :: IsOrdering cmp => [AtFormulaNF cmp] -> BasicClause cmp
fromListNF = foldr addNF emptyClause

modifyFormulaSet :: IsOrdering cmp
                 => (Set (AtFormulaNF cmp) -> Set (AtFormulaNF cmp))
                 -> BasicClause cmp
                 -> BasicClause cmp
modifyFormulaSet _ TrivTaut = TrivTaut
modifyFormulaSet f clause   = BC (f . toFormulaSet $ clause)

{- mergeAllDiamonds: Given

  - a BasicClause cl

  Formulas of the form @_n<r>F_i (1 <= i <= k, F_i is not a nominal)
  are merged in a formula @_n<r>(F_1 v ... v F_k). This should avoid
  the generation of too many new nominals (is this really the case?)

  Observe that, by construction, no BasicClause contain
  formulas of the form @n -n nor @n -True, nor two complementary
  literals
-}
mergeAllDiamonds :: IsOrdering cmp => BasicClause cmp -> BasicClause cmp
mergeAllDiamonds = modifyFormulaSet f
    where f s = runIdentity $ do
                  let fs = Set.toAscList s
                  (theRest, dias) <- return $ mapPartition complexDia fs
                  if null dias
                    then return s
                    else do
                      let classify = classifyListBy (criteria2 label
                                                               (relSym . subf))
                      groupedForms <- return $ classify dias
                      let groups = Map.elems groupedForms
                      finalForms   <- return $ map mergeDiamonds groups
                      return $ (Set.fromAscList theRest) `Set.union`
                               (Set.fromList finalForms)

complexDia :: AtFormulaNF cmp -> Maybe (Formula cmp (At Nom (Diam Opaque)))
complexDia f = doCase (fromNF f) (defaultIs (const Nothing)){
                   atDiamF = Just . onSubf (onSubf opaque)}

mapPartition :: (a -> Maybe b) -> [a] -> ([a], [b])
mapPartition _ []     = ([], [])
mapPartition f (x:xs) = maybe (x:as, bs) (\b -> (as, b:bs)) (f x)
    where (as,bs) = mapPartition f xs

{- mergeDiamonds: Given

    - a nonempty list of formulas of the form [@i<r>f1, ..., @i<r>fn]
      (fi is not a nominal)

    returns the formula @i<r>(f1 v .... v fn)
-}
mergeDiamonds :: IsOrdering cmp
              => [Formula cmp (At Nom (Diam Opaque))]
              -> AtFormulaNF cmp
mergeDiamonds    [f]   = nf f
mergeDiamonds fs@(f:_) = nf $ onSubf (onSubf $ \_ -> takeDisj fs_diam_args) f
  where fs_diam_args = map (subf . subf) fs
mergeDiamonds    _     = error "mergeDiamonds: Can't happen"

-- -----------------------------------------------------
-- -- QuickCheck stuff
-- -----------------------------------------------------

-- this requires undecidable instances
instance (Arbitrary (AtFormulaNF cmp), IsOrdering cmp)
      => Arbitrary (BasicClause cmp) where
    arbitrary   = fromListNF `liftM` arbitrary
    coarbitrary = coarbitrary . toFormulaList

prop_singletonTautGetTaut :: Formula Adm4Test (At Nom Top) -> Bool
prop_singletonTautGetTaut f = isTrivTaut $ singletonClause f

prop_singletonInvalidGetEmpty :: NomSymbol Adm4Test -> Bool
prop_singletonInvalidGetEmpty i = isEmpty $ singletonClause trivFalse
    where trivFalse = at i (neg $ nom i)

prop_addTautGetTaut :: BasicClause Adm4Test
                    -> Formula Adm4Test (At Nom Top)
                    -> Bool
prop_addTautGetTaut c f = isTrivTaut $ add f c

prop_addTrivEqGetTaut :: BasicClause Adm4Test
                      -> NomSymbol Adm4Test
                      -> Bool
prop_addTrivEqGetTaut c i = isTrivTaut $ add trivEq c
    where trivEq = at i (nom i)

prop_addInvalidGetSame :: BasicClause Adm4Test -> NomSymbol Adm4Test -> Bool
prop_addInvalidGetSame c i = add trivFalse c == c
    where trivFalse = at i (neg $ nom i)

prop_neg_isSafeToTestTrivTrue :: Formula Adm4Test (At Nom Opaque) -> Bool
prop_neg_isSafeToTestTrivTrue f = isSafeToTestTrivTrue (neg f) ==
                                  isSafeToTestTrivTrue f


prop_addNegationOfSomeGetTaut :: BasicClause Adm4Test
                              -> Formula Adm4Test (At Nom Opaque)
                              -> Bool
prop_addNegationOfSomeGetTaut c f
    | isSafeToTestTrivTrue f = isTrivTaut $ add (neg f) (add f c)
    | isTrivTrue (neg f)     = isTrivTaut $ add (neg f) (add f c)
    | otherwise              = (isTrivTaut $ add (neg f) (add f c)) ==
                               (isTrivTaut $ add f c)


prop_union :: [AtFormulaNF Adm4Test] -> [AtFormulaNF Adm4Test] -> Bool
prop_union l1 l2 = (fromListNF l1 `union` fromListNF l2) == fromListNF (l1++l2)

prop_read :: BasicClause Adm4Test -> Bool
prop_read c = c == (read . show $ c)


newtype AtDiaForms = AtDiaForms (NomSymbol Adm4Test,
                                 RelSymbol Adm4Test,
                                 [Formula Adm4Test Opaque])
                     deriving (Show, Read)

forms      :: AtDiaForms -> [Formula Adm4Test Opaque]
formsAsDis :: AtDiaForms ->  Formula Adm4Test Disj
asFormula  :: AtDiaForms ->  Formula Adm4Test (At Nom (Diam Disj))
distrAtDia :: AtDiaForms -> [Formula Adm4Test (At Nom (Diam Opaque))]
prefNom    :: AtDiaForms -> NomSymbol Adm4Test

forms      (AtDiaForms (_, _, fs)) = fs
formsAsDis (AtDiaForms (_, _, fs)) = takeDisj fs
asFormula  (AtDiaForms (i, r, fs)) = at i (diamond r (takeDisj fs))
distrAtDia (AtDiaForms (i, r, fs)) = map (at i . diamond r) fs
prefNom    (AtDiaForms (i, _, _))  = i

instance Arbitrary AtDiaForms where
    arbitrary = do
                  n  <- arbitrary
                  r  <- arbitrary
                  fs <- arbitrary
                  let notNom f = doCase (at n $ f) (defaultIs (const True)){
                                                       atNom = const False
                                                    }
                  let nonRels = filter notNom
                  let fs' = nonRels fs
                  if null fs'
                    then do p <- arbitrary
                            return $ AtDiaForms (n, r, [opaque $ prop p])
                    else return $ AtDiaForms (n, r, nub fs')

    coarbitrary = undefined

prop_mergeDiamonds :: AtDiaForms -> Bool
prop_mergeDiamonds x = doCase (fromNF f) (defaultIs (const False)){
                                           atDiamF = comp
                                         }
    where f    = mergeDiamonds (distrAtDia x)
          comp = (opaque (formsAsDis x) ==) . opaque . subf . subf

prop_mergeAllDiamonds :: [AtDiaForms] -> Bool
prop_mergeAllDiamonds xs =
                 (fromList . map asFormula $ xs') ==
                   (mergeAllDiamonds . fromList . concatMap distrAtDia $ xs')
    where xs' = nubBy (\a b -> prefNom a == prefNom b)
                      (filter (not . null . forms) xs)

unit_tests :: UnitTest
unit_tests = [
    ("singleton taut is taut",          runTest prop_singletonTautGetTaut),
    ("singleton invalid is taut",       runTest prop_singletonInvalidGetEmpty),
    ("add a taut, get a taut",          runTest prop_addTautGetTaut),
    ("isSafeToTestTrivTrue closed neg", runTest prop_neg_isSafeToTestTrivTrue),
    ("add a trivial eq, get a taut",    runTest prop_addTrivEqGetTaut),
    ("add invalid, get the same",       runTest prop_addInvalidGetSame),
    ("add negation of prev, get taut",  runTest prop_addNegationOfSomeGetTaut),
    ("union works",                     runTest prop_union),
    ("read/show",                       runTest prop_read),
    ("mergeDiamonds works",             runTest prop_mergeDiamonds),
    ("mergeAllDiamonds workds",         runTest prop_mergeAllDiamonds)
  ]
