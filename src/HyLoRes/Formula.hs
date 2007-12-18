{-# OPTIONS_GHC -fglasgow-exts -fallow-undecidable-instances #-}
----------------------------------------------------
--                                                --
-- HyLoRes.Formula:                               --
-- Formula data type                              --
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
module HyLoRes.Formula(

  -- Signature
  NomSymbol, RelSymbol(..), PropSymbol(..), VarSymbol(..),

  -- nominals
  NomId, spyU, evalPoint, inputNom, toNom,
  level, isSkolemNom, isInputNom, onInvToNom, nomId,

  -- relation symbols
  invRel,

  -- Formula types
  Formula, AtFormula,
  Top, Prop, Nom, SVar, Neg, Conj, Disj, Diam, Box, At, Down, Opaque,

  IsOrdering(..), HsOrd,

  -- formula construction
  nnfAtFormula,
  top, prop, nom, var, at, down, diamond, box, neg, takeConj, takeDisj,
  opaque, asAtOpaque,
  instanceFreeVar, replaceNom, killNom,

  -- formula manipulation
  label, boundVar, subf, onSubf, subfs, relSym, symbol, unNNF,

  flatten,

  unHLR,

  -- Terms
  Symbols(..), asTerm,

  doCase, AtFormulaCases(..), defaultIs,

  -- Unit tests
  unit_tests
)

where

import Test.QuickCheck       ( Arbitrary(..), Gen, Property,
                               oneof, variant, sized, resize )
import Test.QuickCheck.Utils ( isTotalOrder )
import HyLo.Test             ( UnitTest, runTest )

import Control.Monad ( liftM )

import Data.List  ( sort, foldl1' )
import Data.Maybe ( mapMaybe )
import qualified Data.Set as Set

import HyLoRes.Util.Term ( Term(..), TermStruct(..) )
import HyLoRes.Util.Ordering ( metap_trichotomy,
                               metap_irreflexive,
                               metap_antisymmetric,
                               metap_transitive )

import qualified HyLo.Formula as F

import HyLo.Formula.NNF ( NNF(..),
                          HasSubformula(..), HasSubformulas(..),
                          OnSubf(..),
                          HasLabel(..), ModalOp(..), Atom(..),
                          Negation(..),
                          InstanceFreeVar(..),
                          Flatten(..) )
import qualified HyLo.Formula.NNF as NNF

import HyLo.Formula.NNF.TypeLevel ( Top, Prop, Nom, SVar,
                                    Neg, Disj, Conj,
                                    Diam, Box, At, Down,
                                    Opaque )

import HyLo.Signature ( HasSignature(..), nomSymbols, merge,
                        HasVariables(..), IsRelSym(..) )
import HyLo.Model     ( ModelsRel(..), Model, Valuation )

import Text.Read ( Read(..) )
import qualified Text.ParserCombinators.ReadPrec as P ( lift )
import           Text.ParserCombinators.ReadPrec      ( get, choice )
import           Text.ParserCombinators.ReadP         ( string )

-- =============================== Signature ============================ --
--       (this ought to be in a separate module, but ghc's
--        support for mutually recursive modules is quite poor)

newtype VarSymbol  cmp = Var Int deriving(Eq, Arbitrary)

instance IsOrdering cmp => Ord (VarSymbol cmp) where
    compare = compareV

instance Show (VarSymbol cmp) where
    show (Var x) = 'X' : show x

instance Read (VarSymbol cmp) where
    readPrec = do 'X' <- get; Var `liftM` readPrec


newtype PropSymbol cmp = Prop Int deriving(Eq, Arbitrary)

instance IsOrdering cmp => Ord (PropSymbol cmp) where
    compare = compareP

instance Show (PropSymbol cmp) where
    show (Prop p) = 'P' : show p

instance Read (PropSymbol cmp) where
    readPrec = do 'P' <- get; Prop `liftM` readPrec


data RelSymbol cmp = Rel Int | RelInv Int | Univ deriving(Eq)

instance IsOrdering cmp => Ord (RelSymbol cmp) where
    compare = compareR

instance Show (RelSymbol cmp) where
    show (Rel r)    = 'R' : show r
    show (RelInv r) = '-' : show (Rel r)
    show  Univ      = "U"

instance Read (RelSymbol cmp) where
    readPrec = choice [do 'R' <- get; Rel `liftM` readPrec,
                       do '-' <- get; Rel r <- readPrec; return $ RelInv r,
                       do 'U' <- get; return Univ]

instance IsOrdering cmp => IsRelSym (RelSymbol cmp) where
    invRel (Rel r)    = Just (RelInv r)
    invRel (RelInv r) = Just (Rel r)
    invRel Univ       = Nothing


{- Nominals are split in "Input-Nominals" (N_i) and "Calculus-Nominals" (N_c) -}

type    Level  = Int
newtype NomId  = NomId Int deriving(Eq, Ord, Show, Read,
                                    Enum, Num, Real, Integral, Arbitrary)

data NomSymbol cmp where
    NspyU :: NomSymbol cmp
    Neval :: NomSymbol cmp
    Ni    :: NomId -> NomSymbol cmp
    Nc    :: Level -> Formula cmp (At Nom (Diam f)) -> NomSymbol cmp

instance IsOrdering cmp => Eq (NomSymbol cmp) where
    i == j = EQ == compare i j

instance IsOrdering cmp => Ord (NomSymbol cmp) where
    -- In order to guarantee termination, we must check that deeper nominals
    -- are always the greatest in the order. On the other hand, if we have
    -- two nominals on the same level, the greatest must be the one whose
    -- associated formula is the greatest (this is to guarantee i > j iff
    -- tonom(@_i<r>A) > tonom(@_j<r>A))
    -- NspyU and Neval are given a low precedence with no real good reason
    compare  NspyU      NspyU     = EQ
    compare  NspyU      _         = LT
    --
    compare  Neval      Neval     = EQ
    compare  Neval      NspyU     = GT
    compare  Neval      _         = LT
    --
    compare (Ni id1)   (Ni id2)   = compare id1 id2
    compare (Ni _)     (Nc _ _)   = LT
    compare (Ni _)      _         = GT
    --
    compare (Nc l1 f1) (Nc l2 f2) = case compare l1 l2 of
                                        EQ  -> compareF f1 f2
                                        neq -> neq
    compare (Nc _ _)    _         = GT

instance Show (NomSymbol cmp) where
    showsPrec _  NspyU          = showString "N_spy"
    showsPrec _  Neval          = showString "N_eval"
    showsPrec _ (Ni (NomId i))  = showChar 'N' . shows i
    showsPrec _ (Nc l f)        = showString "N_{" . shows l . showString ", " .
                                  shows f . showChar '}'

instance Read (NomSymbol cmp) where
    readPrec = choice [
                   do P.lift (string "N_spy"); return NspyU,
                   --
                   do P.lift (string "N_eval"); return Neval,
                   --
                   do 'N' <- get; (Ni . NomId) `liftM` readPrec,
                   --
                   do P.lift (string "N_{")
                      l   <- readPrec; P.lift (string ", ")
                      f   <- asAtDiamF =<< readPrec
                      '}' <- get
                      return $ Nc l f
               ]

asAtDiamF :: Monad m
          => Formula cmp Opaque
          -> m (Formula cmp (At Nom (Diam Opaque)))
asAtDiamF (F (NNF.Opaque(NNF.At _ (NNF.Diam _ NNF.Nom{})))) = fail "Is a rel"
asAtDiamF (F (NNF.Opaque f@(NNF.At _ (NNF.Diam _ _)))) =
                                           return (onSubf (onSubf opaque) (F f))
asAtDiamF  _ = fail "Not an AtNomDiam formula"


spyU :: NomSymbol cmp
spyU = NspyU

evalPoint :: NomSymbol cmp
evalPoint = Neval

inputNom :: NomId -> NomSymbol cmp
inputNom n = Ni n

isSkolemNom :: NomSymbol cmp -> Bool
isSkolemNom (Nc _ _) = True
isSkolemNom  _      = False

isInputNom :: NomSymbol cmp -> Bool
isInputNom (Ni _) = True
isInputNom _      = False

nomId :: NomSymbol cmp -> Maybe NomId
nomId (Ni i) = Just i
nomId _      = Nothing

level :: NomSymbol cmp -> Level
level NspyU    = 0
level Neval    = 0
level (Ni _)   = 0
level (Nc l _) = l

toNom :: Formula cmp (At Nom (Diam f)) -> NomSymbol cmp
toNom f = Nc (succ . level . symbol . label $ f) f

onInvToNom :: NomSymbol cmp
           -> (forall f . Formula cmp (At Nom (Diam f)) -> r)
           -> Maybe r
onInvToNom (Nc _ f) g = Just $ g f
onInvToNom _        _ = Nothing


-- ============================== Formula ================================== --

newtype Formula cmp f = F{unF :: NNF.Formula (NomSymbol  cmp)
                                             (PropSymbol cmp)
                                             (RelSymbol  cmp)
                                             (VarSymbol  cmp)
                                             f}
nnfAtFormula :: F.Formula (NomSymbol  cmp)
                          (PropSymbol cmp)
                          (RelSymbol  cmp)
                          (VarSymbol  cmp)
             -> Formula cmp (At Nom Opaque)
nnfAtFormula = F . NNF.nnfAtFormula evalPoint


unHLR :: Formula cmp f -> NNF.Formula (NomSymbol  cmp)
                                      (PropSymbol cmp)
                                      (RelSymbol  cmp)
                                      (VarSymbol  cmp)
                                      f
unHLR = unF

lift :: (   NNF.Formula (NomSymbol  cmp)
                        (PropSymbol cmp)
                        (RelSymbol  cmp)
                        (VarSymbol  cmp)
                        f
         -> NNF.Formula (NomSymbol  cmp)
                        (PropSymbol cmp)
                        (RelSymbol  cmp)
                        (VarSymbol cmp)
                        f' )
     -> Formula cmp f
     -> Formula cmp f'
lift fun (F f) = F (fun f)

type AtFormula cmp = Formula cmp (At Nom Opaque)

asAtOpaque :: Formula cmp (At Nom f) -> AtFormula cmp
asAtOpaque = onSubf opaque

instance NNF (Formula cmp f) (NomSymbol  cmp)
                             (PropSymbol cmp)
                             (RelSymbol  cmp)
                             (VarSymbol  cmp) where
    unNNF (F f) = unNNF f

instance Show (Formula cmp f) where
    show = show . unNNF

instance Read (NNF.Formula (NomSymbol  cmp)
                           (PropSymbol cmp)
                           (RelSymbol  cmp)
                           (VarSymbol  cmp) f)
      => Read (Formula cmp f) where
    readPrec = F `liftM` readPrec


instance IsOrdering cmp
      => HasSignature (Formula cmp f) (NomSymbol  cmp)
                                      (PropSymbol cmp)
                                      (RelSymbol  cmp) where
    getSignature (F f) = foldl1' merge (sig_f:sig_sk_noms)
        where sig_f       = getSignature f
              sig_sk_noms = mapMaybe skNomSig . Set.toList . nomSymbols $ sig_f
              skNomSig (Nc _ f') = Just (getSignature f')
              skNomSig _         = Nothing

instance IsOrdering cmp => HasVariables (Formula cmp f) (VarSymbol cmp) where
    getVariables (F f) = getVariables f

data AtFormulaCases f r = Cases{
    atTop     :: f (At Nom Top)           -> r,
    atProp    :: f (At Nom Prop)          -> r,
    atNom     :: f (At Nom Nom)           -> r,
    --
    atNegTop  :: f (At Nom (Neg Top))     -> r,
    atNegProp :: f (At Nom (Neg Prop))    -> r,
    atNegNom  :: f (At Nom (Neg Nom))     -> r,
    --
    atConj    :: f (At Nom Conj)          -> r,
    atDisj    :: f (At Nom Disj)          -> r,
    --
    atDiamNom :: f (At Nom (Diam Nom))    -> r,
    atDiamF   :: f (At Nom (Diam Opaque)) -> r,
    atBoxF    :: f (At Nom (Box  Opaque)) -> r,
    --
    atDownF   :: f (At Nom (Down Opaque)) -> r
}


defaultIs :: (forall a . f (At Nom a) -> r) -> AtFormulaCases f r
defaultIs f = Cases f f f  f f f  f f  f f f  f


doCase :: Formula cmp (At Nom f) -> AtFormulaCases (Formula cmp) r -> r
doCase (F f) cases =
    NNF.doCase f NNF.Cases{
        NNF.atTop  = atTop  cases . F,
        NNF.atProp = atProp cases . F,
        NNF.atNom  = atNom  cases . F,
        --
        NNF.atNegTop  = atNegTop  cases . F,
        NNF.atNegProp = atNegProp cases . F,
        NNF.atNegNom  = atNegNom  cases . F,
        --
        NNF.atConj    = atConj    cases . F,
        NNF.atDisj    = atDisj    cases . F,
        --
        NNF.atDiamNom = atDiamNom cases . F,
        NNF.atDiamF   = atDiamF   cases . onSubf (onSubf opaque) . F,
        NNF.atBoxF    = atBoxF    cases . onSubf (onSubf opaque) . F,
        --
        NNF.atDownF   = atDownF   cases . onSubf (onSubf opaque) . F
    }

instance (IsOrdering cmp, Ord w)
      => ModelsRel (Model w (NomSymbol cmp) (PropSymbol cmp) (RelSymbol cmp),
                    Valuation (VarSymbol cmp) w,
                    w)
                   (Formula cmp f)
                   (NomSymbol  cmp)
                   (PropSymbol cmp)
                   (RelSymbol  cmp)
                   (VarSymbol  cmp) where
    (m,g,w) |= (F f) = (m,g,w) |= f

instance (IsOrdering cmp, Ord w)
      => ModelsRel (Model w (NomSymbol cmp) (PropSymbol cmp) (RelSymbol cmp),
                    Valuation (VarSymbol cmp) w)
                   (Formula cmp (At Nom f))
                   (NomSymbol  cmp)
                   (PropSymbol cmp)
                   (RelSymbol  cmp)
                   (VarSymbol  cmp) where
    (m,g) |= (F f) = (m,g) |= f

instance HasLabel (NNF.Formula (NomSymbol  cmp)
                               (PropSymbol cmp)
                               (RelSymbol  cmp)
                               (VarSymbol  cmp)
                               f)
                  (NNF.Formula (NomSymbol  cmp)
                               (PropSymbol cmp)
                               (RelSymbol  cmp)
                               (VarSymbol  cmp)
                               n)
      => HasLabel (Formula cmp f) (Formula cmp n) where
    label = lift label

boundVar :: Formula cmp (Down f) -> VarSymbol cmp
boundVar (F f) = NNF.boundVar f

instance HasSubformula (NNF.Formula (NomSymbol  cmp)
                                    (PropSymbol cmp)
                                    (RelSymbol  cmp)
                                    (VarSymbol  cmp)) f subf
      => HasSubformula (Formula cmp) f subf where
    subf = lift subf

instance OnSubf (NNF.Formula (NomSymbol  cmp)
                             (PropSymbol cmp)
                             (RelSymbol  cmp)
                             (VarSymbol  cmp)) a b f_a f_b
      => OnSubf (Formula cmp) a b f_a f_b where
    onSubf fun = F . onSubf (unF . fun . F) . unF

instance HasSubformulas (NNF.Formula (NomSymbol  cmp)
                                     (PropSymbol cmp)
                                     (RelSymbol  cmp)
                                     (VarSymbol  cmp)) f
      => HasSubformulas (Formula cmp) f where
    subfs (F f) = map F $ subfs f

instance Flatten (NNF.Formula (NomSymbol  cmp)
                              (PropSymbol cmp)
                              (RelSymbol  cmp)
                              (VarSymbol  cmp) f) flattened
      => Flatten (Formula cmp f) flattened where
    flatten (F f) = flatten f

instance ModalOp (NNF.Formula (NomSymbol  cmp)
                              (PropSymbol cmp)
                              (RelSymbol  cmp)
                              (VarSymbol  cmp)
                              f)
                 (RelSymbol cmp)
      => ModalOp (Formula cmp f) (RelSymbol cmp) where
    relSym (F f) = relSym f

instance Atom (NNF.Formula (NomSymbol  cmp)
                           (PropSymbol cmp)
                           (RelSymbol  cmp)
                           (VarSymbol  cmp) f) r
      => Atom (Formula cmp f) r where
    symbol (F f) = symbol f
    fromSymbol   = F . fromSymbol

instance Negation (NNF.Formula (NomSymbol  cmp)
                               (PropSymbol cmp)
                               (RelSymbol  cmp)
                               (VarSymbol  cmp)) a b
      => Negation (Formula cmp) a b where
    neg (F f) = F (neg f)

instance InstanceFreeVar (NNF.Formula (NomSymbol  cmp)
                                      (PropSymbol cmp)
                                      (RelSymbol  cmp)
                                      (VarSymbol  cmp))
                         (VarSymbol cmp)
                         (NomSymbol cmp)
                         a b
      => InstanceFreeVar (Formula cmp) (VarSymbol cmp) (NomSymbol cmp) a b where
    instanceFreeVar x i (F f) = F (instanceFreeVar x i f)


replaceNom :: IsOrdering cmp
           => NomSymbol cmp
           -> NomSymbol cmp
           -> Formula cmp f
           -> Formula cmp f
replaceNom i i' (F f) = F (NNF.replaceNom i i' f)

killNom :: IsOrdering cmp
        => NomSymbol cmp
        -> NomSymbol cmp
        -> Formula cmp f
        -> Formula cmp f
killNom i i' (F f) = F (NNF.mapSig killIt id id id f)
    where killIt  j | j == i = i'
          killIt (Nc _ f')   = toNom (killNom i i' f')
          killIt  j          = j

class IsOrdering cmp where
    compareV   :: VarSymbol  cmp -> VarSymbol  cmp -> Ordering
    compareP   :: PropSymbol cmp -> PropSymbol cmp -> Ordering
    compareR   :: RelSymbol  cmp -> RelSymbol  cmp -> Ordering
    compareF   :: Formula cmp f1 -> Formula cmp f2 -> Ordering

instance IsOrdering cmp => Eq (Formula cmp f) where
    f1 == f2 = (unF f1) == (unF f2)

instance IsOrdering cmp => Ord (Formula cmp f) where
    compare = compareF


data HsOrd

-- default haskell ordering (not an admissible ordering)
instance IsOrdering HsOrd where
    compareV (Var  x)   (Var  y)   = compare x y
    compareP (Prop p)   (Prop q)   = compare p q
    compareR (Rel    r) (Rel    s) = compare r s
    compareR (RelInv r) (RelInv s) = compare r s
    compareR (RelInv _) (Rel    _) = GT
    compareR (Rel    _) (RelInv _) = LT
    compareR (Rel    _)  Univ      = GT
    compareR (RelInv _)  Univ      = GT
    compareR  Univ       Univ      = EQ
    compareR  Univ       _         = LT
    compareF f1         f2         = compare (unNNF f1) (unNNF f2)

-- =============== Public constructors for formulas ================= --

opaque :: Formula cmp f -> Formula cmp Opaque
opaque = lift NNF.opaque

top :: Formula cmp Top
top = F NNF.Top

prop :: PropSymbol cmp -> Formula cmp Prop
prop = fromSymbol

nom :: NomSymbol cmp -> Formula cmp Nom
nom = fromSymbol

var :: VarSymbol cmp -> Formula cmp SVar
var = fromSymbol

at ::  NomSymbol cmp -> Formula cmp f -> Formula cmp (At Nom f)
at i   = lift (NNF.At i)

down :: VarSymbol cmp -> Formula cmp f -> Formula cmp (Down f)
down x = lift (NNF.Down x)

diamond :: RelSymbol cmp -> Formula cmp f -> Formula cmp (Diam f)
diamond r (F f) = F (NNF.Diam r f)

box :: RelSymbol cmp -> Formula cmp f -> Formula cmp (Box f)
box r (F f) = F (NNF.Box r f)


-- disjunctions and conjunctions are sorted to obtain a normal representation

takeDisj :: IsOrdering cmp => [Formula cmp f] -> Formula cmp Disj
takeDisj f = F . NNF.Disj . sort $ map unF f

takeConj :: IsOrdering cmp => [Formula cmp f] -> Formula cmp Conj
takeConj f = F . NNF.Conj . sort $ map unF f


-- =================== Terms (for orderings) =============== --

data Symbols cmp = SymTop
                 | SymNom  (NomSymbol cmp)
                 | SymProp (PropSymbol cmp)
                 | SymVar (VarSymbol cmp)
                 | SymNeg
                 | SymConj Int
                 | SymDisj Int
                 | SymAt
                 | SymDown
                 | SymRel  (RelSymbol cmp)
                 | SymBox
                 | SymDia
                 deriving (Eq, Show)

instance TermStruct (Formula cmp f) (Symbols cmp) where
    asTerm (F f) = asTerm' f

asTerm' :: NNF.Formula (NomSymbol  cmp)
                       (PropSymbol cmp)
                       (RelSymbol  cmp)
                       (VarSymbol  cmp)
                       f
        -> Term (Symbols cmp)
asTerm'  NNF.Top        = Term SymTop      []
asTerm' (NNF.Nom  i)    = Term (SymNom  i) []
asTerm' (NNF.Prop p)    = Term (SymProp p) []
asTerm' (NNF.SVar x)    = Term (SymVar  x) []
--
asTerm'  NNF.NegTop     = Term SymNeg [Term  SymTop     []]
asTerm' (NNF.NegNom  i) = Term SymNeg [Term (SymNom i)  []]
asTerm' (NNF.NegProp p) = Term SymNeg [Term (SymProp p) []]
asTerm' (NNF.NegSVar x) = Term SymNeg [Term (SymVar x)  []]
--
asTerm' (NNF.Conj fs)   = Term (SymConj $ length fs) (map asTerm' fs)
asTerm' (NNF.Disj fs)   = Term (SymDisj $ length fs) (map asTerm' fs)
--
asTerm' (NNF.At  i f)   = Term SymAt   [asTerm' (NNF.Nom  i), asTerm' f]
asTerm' (NNF.Atv x f)   = Term SymAt   [asTerm' (NNF.SVar x), asTerm' f]
--
asTerm' (NNF.Down x f)  = Term SymDown [asTerm' (NNF.SVar x), asTerm' f]
--
asTerm' (NNF.Box  r f)  = Term SymBox  [Term (SymRel r) [], asTerm' f]
asTerm' (NNF.Diam r f)  = Term SymDia  [Term (SymRel r) [], asTerm' f]
--
asTerm' (NNF.Opaque f)  = asTerm' f


---------------------------------------
-- QuickCheck stuff                  --
---------------------------------------

instance Arbitrary (NNF.Formula (NomSymbol  cmp)
                                (PropSymbol cmp)
                                (RelSymbol  cmp)
                                (VarSymbol  cmp) f)
      => Arbitrary (Formula cmp f) where
    arbitrary = liftM F arbitrary
    --
    coarbitrary (F f) = coarbitrary f


instance Arbitrary (RelSymbol cmp) where
    arbitrary = oneof [liftM Rel    arbitrary,
                       liftM RelInv arbitrary,
                       return Univ]

    coarbitrary (Rel    r) = variant 0 . coarbitrary r
    coarbitrary (RelInv r) = variant 1 . coarbitrary r
    coarbitrary  Univ      = variant 3

instance Arbitrary (NomSymbol cmp) where
    arbitrary = sized arb
        where arb 0 = oneof [return NspyU, return Neval, liftM Ni arbitrary]
              arb n = oneof [return NspyU,
                             return Neval,
                             liftM Ni arbitrary,
                             resize (n `div` 2) $ do
                                a <- arbitrary
                                let at_f = a :: AtFormula cmp
                                doCase at_f (defaultIs mkNomC) {
                                           -- this is to avoid toNom(@i<>j)
                                           atNom = \f -> mkNomC $ onSubf neg  f
                                           }
                            ]
    coarbitrary NspyU    = variant 0 . coarbitrary ()
    coarbitrary Neval    = variant 1 . coarbitrary ()
    coarbitrary (Ni i)   = variant 2 . coarbitrary i
    coarbitrary (Nc _ f) = variant 3 . coarbitrary (onSubf opaque f)


mkNomC ::  forall cmp .
           (forall f . Formula cmp (At Nom f)
        -> Gen (NomSymbol cmp))
mkNomC f = do r <- arbitrary
              return (toNom $ onSubf (diamond r) f)


prop_read_VarSymbol :: VarSymbol HsOrd -> Bool
prop_read_VarSymbol x = x == (read . show $ x)

prop_read_PropSymbol :: PropSymbol HsOrd -> Bool
prop_read_PropSymbol p = p == (read . show $ p)

prop_read_RelSymbol :: RelSymbol HsOrd -> Bool
prop_read_RelSymbol r = r == (read . show $ r)

prop_read_NomSymbol :: NomSymbol HsOrd -> Bool
prop_read_NomSymbol i = i == (read . show $ i)

prop_read_Opaque :: Formula HsOrd Opaque -> Bool
prop_read_Opaque f = f == (read . show $ f)

prop_read_AtNomOpaque :: Formula HsOrd (At Nom Opaque) -> Bool
prop_read_AtNomOpaque f = f == (read . show $ f)


prop_ord_trichotomy_NomSymbol :: NomSymbol HsOrd -> NomSymbol HsOrd -> Bool
prop_ord_trichotomy_NomSymbol = metap_trichotomy compare

prop_ord_irreflexive_NomSymbol :: NomSymbol HsOrd ->  Bool
prop_ord_irreflexive_NomSymbol = metap_irreflexive compare

prop_ord_antisymmetric_NomSymbol :: NomSymbol HsOrd -> NomSymbol HsOrd -> Bool
prop_ord_antisymmetric_NomSymbol = metap_antisymmetric compare

prop_ord_transitive_NomSymbol :: NomSymbol HsOrd
                              -> NomSymbol HsOrd
                              -> NomSymbol HsOrd
                              -> Property
prop_ord_transitive_NomSymbol = metap_transitive compare

prop_ord_isTotalOrder_RelSymbol :: RelSymbol HsOrd
                                -> RelSymbol HsOrd
                                -> Property
prop_ord_isTotalOrder_RelSymbol = isTotalOrder

prop_ord_transitive_RelSymbol :: RelSymbol HsOrd
                                -> RelSymbol HsOrd
                                -> RelSymbol HsOrd
                                -> Property
prop_ord_transitive_RelSymbol = metap_transitive compare

prop_killNom_kills :: NomSymbol HsOrd
                   -> NomSymbol HsOrd
                   -> Formula HsOrd Opaque
                   -> Bool
prop_killNom_kills i j f =  (not $ i `Set.member` noms_f)
                             || (j `Set.member` noms_f'
                                 && (i `Set.member` noms_j
                                     || (not $ i `Set.member` noms_f')))
    where noms_f  = nomSymbols . getSignature $ f
          noms_f' = nomSymbols . getSignature $ killNom i j f
          noms_j  = nomSymbols . getSignature $ nom j

unit_tests :: UnitTest
unit_tests = [
    ("read/show - PropSymbol",        runTest prop_read_PropSymbol),
    ("read/show - NomSymbol",         runTest prop_read_NomSymbol),
    ("read/show - RelSymbol",         runTest prop_read_RelSymbol),
    ("read/show - VarSymbol",         runTest prop_read_VarSymbol),
    ("read/show - F Opaque",          runTest prop_read_Opaque),
    ("read/show - F (At Nom Opaque)", runTest prop_read_AtNomOpaque),
    --
    ("ord trichotomy    - NomSymbol", runTest prop_ord_trichotomy_NomSymbol),
    ("ord irreflexive   - NomSymbol", runTest prop_ord_irreflexive_NomSymbol),
    ("ord antisymmetric - NomSymbol", runTest prop_ord_antisymmetric_NomSymbol),
    ("ord transitive    - NomSymbol", runTest prop_ord_transitive_NomSymbol),
    ("total order - RelSymbol",       runTest prop_ord_isTotalOrder_RelSymbol),
    ("transitive  - RelSymbol",       runTest prop_ord_transitive_RelSymbol),
    --
    ("killNom removes in to_nom",     runTest prop_killNom_kills)
  ]
