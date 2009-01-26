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
  Signature, NomSym, RelSym(..), PropSym(..), VarSym(..),

  -- nominals
  NomId, spyU, evalPoint, inputNom, toNom,
  level, isSkolemNom, isInputNom, onInvToNom, nomId,

  -- relation symbols
  invRel,

  -- Formula types
  Formula, AtFormula,
  Top, Prop, Nom, SVar, Neg, Conj, Disj, Diam, Box, At, Down, Opaque,

  -- formula construction
  nnfAtFormula,
  top, prop, nom, var, at, down, diamond, box, neg, takeConj, takeDisj,
  opaque, asAtOpaque,
  instanceFreeVar, replaceNom, killNom,

  -- formula manipulation
  label, boundVar, subf, onSubf, subfs, relSym, symbol, unNNF,

  flatten,

  unHLR,

  specialize,

  -- Unit tests
  unit_tests
)

where

import Test.QuickCheck       ( Arbitrary(..), Gen, Property,
                               forAll, oneof, variant, sized, resize )
import Test.QuickCheck.Utils ( isTotalOrder )
import HyLo.Test             ( UnitTest, runTest )

import Control.Monad ( liftM )

import Data.List  ( sort, foldl1' )
import Data.Maybe ( mapMaybe )
import qualified Data.Set as Set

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
                                    Opaque,
                                    Specializable(..), Spec(..) )

import qualified HyLo.Signature as S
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

type Signature = S.Signature NomSym PropSym RelSym

newtype VarSym = Var Int deriving (Eq, Ord, Enum, Arbitrary)

instance Show VarSym where
    show (Var x) = 'X' : show x

instance Read VarSym where
    readPrec = do 'X' <- get; Var `liftM` readPrec


newtype PropSym = Prop Int deriving (Eq, Ord, Arbitrary)

instance Show PropSym where
    show (Prop p) = 'P' : show p

instance Read PropSym where
    readPrec = do 'P' <- get; Prop `liftM` readPrec


-- the order of the constructors guarantee
-- Univ < Rel _ < RelInv _
data RelSym = Univ | Rel Int | RelInv Int deriving (Eq, Ord)

instance Show RelSym where
    show (Rel r)    = 'R' : show r
    show (RelInv r) = '-' : show (Rel r)
    show  Univ      = "U"

instance Read RelSym where
    readPrec = choice [do 'R' <- get; Rel `liftM` readPrec,
                       do '-' <- get; Rel r <- readPrec; return $ RelInv r,
                       do 'U' <- get; return Univ]

instance IsRelSym RelSym where
    invRel (Rel r)    = Just (RelInv r)
    invRel (RelInv r) = Just (Rel r)
    invRel Univ       = Nothing


{- Nominals are split in "Input-Nominals" (N_i) and "Calculus-Nominals" (N_c) -}

type    Level  = Int
newtype NomId  = NomId Int deriving(Eq, Ord, Show, Read,
                                    Enum, Num, Real, Integral, Arbitrary)

data NomSym = NspyU
            | Neval
            | Ni NomId
            | Nc Level (Formula (At Nom (Diam Opaque)))
             deriving (Eq)

instance Ord NomSym where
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
                                        EQ  -> compare f1 f2
                                        neq -> neq
    compare (Nc _ _)    _         = GT

instance Show NomSym where
    showsPrec _  NspyU          = showString "N_spy"
    showsPrec _  Neval          = showString "N_eval"
    showsPrec _ (Ni (NomId i))  = showChar 'N' . shows i
    showsPrec _ (Nc l f)        = showString "N_{" . shows l . showString ", " .
                                  shows f . showChar '}'

instance Read NomSym where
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
          => Formula Opaque
          -> m (Formula (At Nom (Diam Opaque)))
asAtDiamF (F (NNF.Opaque(NNF.At _ (NNF.Diam _ NNF.Nom{})))) = fail "Is a rel"
asAtDiamF (F (NNF.Opaque f@(NNF.At _ (NNF.Diam _ _)))) =
                                           return (onSubf (onSubf opaque) (F f))
asAtDiamF  _ = fail "Not an AtNomDiam formula"


spyU :: NomSym
spyU = NspyU

evalPoint :: NomSym
evalPoint = Neval

inputNom :: NomId -> NomSym
inputNom n = Ni n

isSkolemNom :: NomSym -> Bool
isSkolemNom (Nc _ _) = True
isSkolemNom  _      = False

isInputNom :: NomSym -> Bool
isInputNom (Ni _) = True
isInputNom _      = False

nomId :: NomSym -> Maybe NomId
nomId (Ni i) = Just i
nomId _      = Nothing

level :: NomSym -> Level
level NspyU    = 0
level Neval    = 0
level (Ni _)   = 0
level (Nc l _) = l

toNom :: Formula (At Nom (Diam f)) -> NomSym
toNom f = Nc (succ . level . symbol . label $ f) (onSubf (onSubf opaque) f)

onInvToNom :: NomSym
           -> (forall f . Formula (At Nom (Diam f)) -> r)
           -> Maybe r
onInvToNom (Nc _ f) g = Just $ g f
onInvToNom _        _ = Nothing


-- ============================== Formula ================================== --

type NNF_Formula = NNF.Formula NomSym PropSym RelSym VarSym

newtype Formula f = F {unF :: NNF_Formula f}
                     deriving Eq

nnfAtFormula :: F.Formula NomSym PropSym RelSym VarSym
             -> Formula (At Nom Opaque)
nnfAtFormula = F . NNF.nnfAtFormula evalPoint


unHLR :: Formula f -> NNF_Formula f
unHLR = unF

lift :: (NNF_Formula f -> NNF_Formula f') -> Formula f -> Formula f'
lift fun (F f) = F (fun f)

type AtFormula = Formula (At Nom Opaque)

asAtOpaque :: Formula (At Nom f) -> AtFormula
asAtOpaque = onSubf opaque

instance NNF (Formula f) NomSym PropSym RelSym VarSym where
    unNNF (F f) = unNNF f

instance Specializable Formula where
    specialize (F f) = case specialize f of
                           AtTop     f' -> (AtTop     . F) f'
                           AtProp    f' -> (AtProp    . F) f'
                           AtNom     f' -> (AtNom     . F) f'
                           --
                           AtNegTop  f' -> (AtNegTop  . F) f'
                           AtNegProp f' -> (AtNegProp . F) f'
                           AtNegNom  f' -> (AtNegNom  . F) f'
                           --
                           AtDisj    f' -> (AtDisj    . F) f'
                           AtConj    f' -> (AtConj    . F) f'
                           --
                           AtDiamNom f' -> (AtDiamNom . F) f'
                           AtDiamF   f' -> (AtDiamF   . F) f'
                           AtBoxF    f' -> (AtBoxF    . F) f'
                           --
                           AtDownF   f' -> (AtDownF   . F) f'

instance Show (Formula f) where
    show = show . unNNF

instance Read (NNF_Formula f) => Read (Formula f)
    where readPrec = F `liftM` readPrec


instance HasSignature (Formula f) NomSym PropSym RelSym where
    getSignature (F f) = foldl1' merge (sig_f:sig_sk_noms)
        where sig_f       = getSignature f
              sig_sk_noms = mapMaybe skNomSig . Set.toList . nomSymbols $ sig_f
              skNomSig (Nc _ f') = Just (getSignature f')
              skNomSig _         = Nothing

instance HasVariables (Formula f) VarSym where
    getVariables (F f) = getVariables f

instance Ord w
      => ModelsRel (Model w NomSym PropSym RelSym, Valuation VarSym w, w)
                   (Formula f) NomSym PropSym RelSym VarSym where
    (m,g,w) |= (F f) = (m,g,w) |= f

instance Ord w
      => ModelsRel (Model w NomSym PropSym RelSym, Valuation VarSym w)
                   (Formula (At Nom f)) NomSym PropSym RelSym VarSym where
    (m,g) |= (F f) = (m,g) |= f

instance HasLabel (Formula (At Nom f)) (Formula Nom) where
    label = lift label

boundVar :: Formula (Down f) -> VarSym
boundVar (F f) = NNF.boundVar f

instance HasSubformula NNF_Formula f subf => HasSubformula Formula f subf where
    subf = lift subf

instance OnSubf NNF_Formula a b f_a f_b => OnSubf Formula a b f_a f_b where
    onSubf fun = F . onSubf (unF . fun . F) . unF

instance HasSubformulas NNF_Formula f => HasSubformulas Formula f where
    subfs (F f) = map F $ subfs f

instance Flatten (NNF_Formula f) flat => Flatten (Formula f) flat where
    flatten (F f) = flatten f

instance ModalOp (NNF_Formula f) RelSym => ModalOp (Formula f) RelSym where
    relSym (F f) = relSym f

instance Atom (NNF_Formula f) r => Atom (Formula f) r where
    symbol (F f) = symbol f
    fromSymbol   = F . fromSymbol

instance Negation NNF_Formula a b => Negation Formula a b where
    neg (F f) = F (neg f)

instance InstanceFreeVar NNF_Formula VarSym NomSym a b =>
         InstanceFreeVar Formula     VarSym NomSym a b where
    instanceFreeVar x i (F f) = F (instanceFreeVar x i f)


replaceNom :: NomSym -> NomSym -> Formula f -> Formula f
replaceNom i i' (F f) = F (NNF.replaceNom i i' f)

killNom :: NomSym -> NomSym -> Formula f -> Formula f
killNom i i' (F f) = F (NNF.mapSig killIt id id id f)
    where killIt  j | j == i = i'
          killIt (Nc _ f')   = toNom (killNom i i' f')
          killIt  j          = j

-- =============== Public constructors for formulas ================= --

opaque :: Formula f -> Formula Opaque
opaque = lift NNF.opaque

top :: Formula Top
top = F NNF.Top

prop :: PropSym -> Formula Prop
prop = fromSymbol

nom :: NomSym-> Formula Nom
nom = fromSymbol

var :: VarSym -> Formula SVar
var = fromSymbol

at ::  NomSym -> Formula f -> Formula (At Nom f)
at i   = lift (NNF.At i)

down :: VarSym -> Formula f -> Formula (Down f)
down x = lift (NNF.Down x)

diamond :: RelSym -> Formula f -> Formula (Diam f)
diamond r (F f) = F (NNF.Diam r f)

box :: RelSym -> Formula f -> Formula (Box f)
box r (F f) = F (NNF.Box r f)


-- disjunctions and conjunctions are sorted to obtain a normal representation

takeDisj :: [Formula f] -> Formula Disj
takeDisj f@(_:_:_) = F . NNF.Disj . sort $ map unF f
takeDisj _         = error "takeDisj: not enough disjuncts"

takeConj :: [Formula f] -> Formula Conj
takeConj f@(_:_:_) = F . NNF.Conj . sort $ map unF f
takeConj _         = error "takeConj: not enough conjuncts"

-- ================== Admissible ordering ============

args :: Formula a -> [Formula Opaque]
args (F f) = non_opaque args' f
  where args' :: NNF_Formula f -> [Formula Opaque]
        args' NNF.Top         = []
        args' NNF.Nom{}       = []
        args' NNF.Prop{}      = []
        args' NNF.SVar{}      = []
        --
        args'   NNF.NegTop    = [opaque top]
        args' a@NNF.NegNom{}  = [op $ subf a]
        args' a@NNF.NegProp{} = [op $ subf a]
        args' a@NNF.NegSVar{} = [op $ subf a]
        --
        -- observe that when turning @_aF to a term structure,
        -- the nominal (or var) must be the second argument
        args' (NNF.Conj fs)   = map op fs
        args' (NNF.Disj fs)   = map op fs
        --
        args' (NNF.At  i f')  = [op f', opaque $ nom i]
        args' (NNF.Atv x f')  = [op f', opaque $ var x]
        --
        args' (NNF.Down x f') = [opaque $ var x, op f']
        --
        args' (NNF.Box  _ f') = [op f']
        args' (NNF.Diam _ f') = [op f']
        --
        args' (NNF.Opaque _)  = error "args': opaque!"
        --
        op = F . NNF.opaque

instance Ord (Formula f) where
    compare f1 f2 = compareF f1 f2

compareF :: Formula f -> Formula g -> Ordering
compareF = cmp_kbo


cmp_kbo :: Formula a -> Formula b -> Ordering
cmp_kbo (F f1) (F f2) = non_opaque2 (\f g -> snd $ kbo f g 0) f1 f2

kbo :: NNF_Formula a -> NNF_Formula b -> Int -> (Int, Ordering)
kbo s t wb_i = case compare wb_f 0 of
                 EQ  -> case cmp_head of
                          EQ  -> (wb_f, lex_res)
                          res -> (wb_f, res)
                 res -> (wb_f, res)
    where cmp_head        = compareHead s t
          (wb_f, lex_res) = if cmp_head == EQ then
                              let (wb_s, res) = kbolex s t wb_i
                              in  (wb_s + weightHead s - weightHead t, res)
                            else
                              (wb_i + phi s - phi t,
                               error $ "lex_res shouldn't be used! ")

kbolex :: NNF_Formula a -> NNF_Formula b -> Int -> (Int, Ordering)
kbolex = non_opaque2 kbolex'
  where
   kbolex' :: NNF_Formula a -> NNF_Formula b -> Int -> (Int, Ordering)
   kbolex'  NNF.Top      _           wb = (wb, EQ)
   kbolex' (NNF.Nom  i) (NNF.Nom  j) wb = (wb, compare i j)
   kbolex' (NNF.Prop p) (NNF.Prop q) wb = (wb, compare p q)
   kbolex' (NNF.SVar x) (NNF.SVar y) wb = (wb, compare x y)
   --
   kbolex'  NNF.NegTop      _ wb              = (wb, EQ)
   kbolex' (NNF.NegNom  i) (NNF.NegNom  j) wb = (wb, compare i j)
   kbolex' (NNF.NegProp p) (NNF.NegProp q) wb = (wb, compare p q)
   kbolex' (NNF.NegSVar x) (NNF.NegSVar y) wb = (wb, compare x y)
   --
   kbolex' (NNF.Conj fs) (NNF.Conj gs) wb = kbolex_list fs gs wb
   kbolex' (NNF.Disj fs) (NNF.Disj gs) wb = kbolex_list fs gs wb
   --
     -- observe that when turning @_aF to a term structure,
     -- the nominal (or var) must be the second argument
   kbolex' (NNF.At  i f) (NNF.At  j g) wb = case kbo f g wb of
                                               (wb', EQ) -> (wb', compare i j)
                                               res       -> res
   kbolex' (NNF.Atv x f) (NNF.Atv y g) wb = case kbo f g wb of
                                               (wb', EQ) -> (wb', compare x y)
                                               res       -> res
   --
   kbolex' (NNF.Down x f) (NNF.Down y g) wb= case kbo f g wb of
                                                (wb', EQ) -> (wb', compare x y)
                                                res       -> res
   --
   kbolex' (NNF.Box  _ f) (NNF.Box  _ g) wb = kbo f g wb 
   kbolex' (NNF.Diam _ f) (NNF.Diam _ g) wb = kbo f g wb
   --
   kbolex' (NNF.Opaque _) _               _ = error "kbolex': opaque l!"
   kbolex' _              (NNF.Opaque _)  _ = error "kbolex': opaque r!"
   --
   kbolex' s t _ = error $ unlines ["kbolex' - non equal:",
                                    "   s = " ++ show s,
                                    "   t = " ++ show t]
   --
   kbolex_list :: [NNF_Formula a]-> [NNF_Formula b]-> Int -> (Int,Ordering)
   kbolex_list [] [] wb = (wb, EQ)
   kbolex_list (f:fs) (g:gs) wb = case kbo f g wb of
                                     (wb', EQ)  -> kbolex_list fs gs wb'
                                     (wb', res) -> (wb' + sum_phi fs
                                                        - sum_phi gs,res)
   kbolex_list _ _ _            = error "kbolex_list: wrong arity"
   --
   sum_phi = sum . map phi


non_opaque :: (forall a . NNF_Formula a -> b) -> NNF_Formula a' -> b
non_opaque fun (NNF.Opaque f') = fun f'
non_opaque fun  f              = fun f

non_opaque2 :: (forall a b . NNF_Formula a -> NNF_Formula b -> c)
            -> (NNF_Formula a' -> NNF_Formula b' -> c)
non_opaque2 fun f = non_opaque (non_opaque fun f)

phi :: NNF_Formula a -> Int
phi = non_opaque phi'
    where phi' :: NNF_Formula a -> Int
          phi' a@NNF.Top       = weightHead a
          phi' a@NNF.Nom{}     = weightHead a
          phi' a@NNF.Prop{}    = weightHead a
          phi' a@NNF.SVar{}    = weightHead a
          --
          phi' a@NNF.NegTop    = weightHead a
          phi' a@NNF.NegNom{}  = weightHead a
          phi' a@NNF.NegProp{} = weightHead a
          phi' a@NNF.NegSVar{} = weightHead a
          --
          phi' (NNF.Conj fs)   = sum $ map phi fs
          phi' (NNF.Disj fs)   = sum $ map phi fs
          --
          phi' (NNF.At  i f')  = weightHead (NNF.Nom i)  + phi f'
          phi' (NNF.Atv x f')  = weightHead (NNF.SVar x) + phi f'
          --
          phi' (NNF.Down x f') = weightHead (NNF.SVar x) + phi f'
          --
          phi' f@(NNF.Box  _ f') = weightHead f + phi f'
          phi' f@(NNF.Diam _ f') = weightHead f + phi f'
          --
          phi' (NNF.Opaque _)  = error "phi: opaque!"

compareHead :: NNF_Formula a -> NNF_Formula b -> Ordering
compareHead = non_opaque2 cmpHead
    where cmpHead :: NNF_Formula a -> NNF_Formula b -> Ordering
          cmpHead (NNF.Nom  i)    (NNF.Nom  j)    = compare i j
          cmpHead (NNF.Prop p)    (NNF.Prop q)    = compare p q
          cmpHead (NNF.SVar x)    (NNF.SVar y)    = compare x y
          --
          cmpHead (NNF.NegNom  i) (NNF.NegNom  j) = compare i j
          cmpHead (NNF.NegProp p) (NNF.NegProp q) = compare p q
          cmpHead (NNF.NegSVar x) (NNF.NegSVar y) = compare x y
          --
          cmpHead (NNF.Diam r _)  (NNF.Diam s _)  = compare r s
          cmpHead (NNF.Box  r _)  (NNF.Box  s _)  = compare r s
          --
          cmpHead (NNF.Conj xs)   (NNF.Conj ys)   = cmpLen xs ys
          cmpHead (NNF.Disj xs)   (NNF.Disj ys)   = cmpLen xs ys
          --
          cmpHead  f g = case compare (weightHead f) (weightHead g) of
                            EQ  -> compare (linear f) (linear g)
                            res -> res
          --
          cmpLen  [] [] = EQ
          cmpLen  []  _ = LT
          cmpLen  _  [] = GT
          cmpLen (_:xs) (_:ys) = cmpLen xs ys
          --
          linear :: NNF_Formula a -> Int
          linear NNF.Nom{}     = 0
          linear NNF.Top       = 1
          linear NNF.At{}      = 2
          linear NNF.Atv{}     = 3
          linear NNF.SVar{}    = 4
          linear NNF.Down{}    = 5
          linear NNF.Diam{}    = 6
          linear NNF.Box{}     = 7
          linear NNF.Prop{}    = 8
          linear NNF.Conj{}    = 9
          linear NNF.Disj{}    = 10
          linear NNF.NegNom{}  = 11
          linear NNF.NegTop{}  = 12
          linear NNF.NegSVar{} = 13
          linear NNF.NegProp{} = 14
          linear NNF.Opaque{}  = error "linear: opaque!"

weightHead :: NNF_Formula a -> Int
weightHead = non_opaque weightHead'
    where weightHead' :: NNF_Formula a -> Int
            -- all nominals weight the same, and less than the rest
          weightHead'  NNF.Nom{}     = 1
            -- @ and top are unimportant, so they weight little
          weightHead'  NNF.Top       = 2
          weightHead'  NNF.At{}      = 2
          weightHead'  NNF.Atv{}     = 2
            -- down and variables weight little, so we try to postpone loop
            -- inducing formulas
          weightHead'  NNF.SVar{}    = 2
          weightHead'  NNF.Down{}    = 2
            --
          weightHead'  NNF.Diam{}    = 4
            -- boxes weight more than diamonds
          weightHead'  NNF.Box{}     = 5
            -- we favor @ip over @i<>j, etc
          weightHead'  NNF.Prop{}    = 30
          weightHead' (NNF.Conj fs)  = 50 + length fs
          weightHead' (NNF.Disj fs)  = 60 + length fs
            -- neg's like in @i-p, weight a lot, so we can favour resolution
            -- over other structural rules
          weightHead'  NNF.NegNom{}  = 201
          weightHead'  NNF.NegTop    = 202
          weightHead'  NNF.NegSVar{} = 202
          weightHead'  NNF.NegProp{} = 230
          weightHead'  NNF.Opaque{}  = error "weightHead': can't happen"

---------------------------------------
-- QuickCheck stuff                  --
---------------------------------------

instance Arbitrary (NNF_Formula f) => Arbitrary (Formula f) where
    arbitrary = liftM F arbitrary
    --
    coarbitrary (F f) = coarbitrary f


instance Arbitrary RelSym where
    arbitrary = oneof [liftM Rel    arbitrary,
                       liftM RelInv arbitrary,
                       return Univ]
    --
    coarbitrary (Rel    r) = variant 0 . coarbitrary r
    coarbitrary (RelInv r) = variant 1 . coarbitrary r
    coarbitrary  Univ      = variant 3

instance Arbitrary NomSym where
    arbitrary = sized arb
        where arb 0 = oneof [return NspyU, return Neval, liftM Ni arbitrary]
              arb n = oneof [return NspyU,
                             return Neval,
                             liftM Ni arbitrary,
                             resize (n `div` 2) $ do
                                a <- arbitrary
                                let at_f = a :: AtFormula
                                case specialize at_f of
                                    AtNom f -> mkNomC $ onSubf neg f
                                    _       -> mkNomC at_f
                            ]
    --
    coarbitrary NspyU    = variant 0 . coarbitrary ()
    coarbitrary Neval    = variant 1 . coarbitrary ()
    coarbitrary (Ni i)   = variant 2 . coarbitrary i
    coarbitrary (Nc _ f) = variant 3 . coarbitrary (onSubf opaque f)


mkNomC :: Formula (At Nom f) -> Gen NomSym
mkNomC f = do r <- arbitrary
              return (toNom $ onSubf (diamond r) f)


prop_read_VarSym :: VarSym -> Bool
prop_read_VarSym x = x == (read . show $ x)

prop_read_PropSym :: PropSym -> Bool
prop_read_PropSym p = p == (read . show $ p)

prop_read_RelSym :: RelSym -> Bool
prop_read_RelSym r = r == (read . show $ r)

prop_read_NomSym :: NomSym -> Bool
prop_read_NomSym i = i == (read . show $ i)

prop_read_Opaque :: Formula Opaque -> Bool
prop_read_Opaque f = f == (read . show $ f)

prop_read_AtNomOpaque :: Formula (At Nom Opaque) -> Bool
prop_read_AtNomOpaque f = f == (read . show $ f)


prop_ord_trichotomy_NomSym :: NomSym -> NomSym -> Bool
prop_ord_trichotomy_NomSym = metap_trichotomy compare

prop_ord_irreflexive_NomSym :: NomSym ->  Bool
prop_ord_irreflexive_NomSym = metap_irreflexive compare

prop_ord_antisymmetric_NomSym :: NomSym -> NomSym -> Bool
prop_ord_antisymmetric_NomSym = metap_antisymmetric compare

prop_ord_transitive_NomSym :: NomSym -> NomSym -> NomSym -> Property
prop_ord_transitive_NomSym = metap_transitive compare

prop_ord_isTotalOrder_RelSym :: RelSym -> RelSym -> Property
prop_ord_isTotalOrder_RelSym = isTotalOrder

prop_ord_transitive_RelSym :: RelSym -> RelSym -> RelSym -> Property
prop_ord_transitive_RelSym = metap_transitive compare

prop_trichotomy_Opaque :: Formula Opaque -> Formula Opaque -> Bool
prop_trichotomy_Opaque = metap_trichotomy compare

prop_irreflexive_Opaque :: Formula Opaque -> Bool
prop_irreflexive_Opaque = metap_irreflexive compare

prop_antisymmetric_Opaque :: Formula Opaque -> Formula Opaque -> Bool
prop_antisymmetric_Opaque = metap_antisymmetric compare

prop_transitive_Opaque :: Formula Opaque
                       -> Formula Opaque
                       -> Formula Opaque
                       -> Property
prop_transitive_Opaque = metap_transitive compare

prop_subformulaProperty :: Formula Opaque -> Bool
prop_subformulaProperty f = all (f >) $ args f

prop_rewriteOrd :: Int
                -> Formula Opaque
                -> Formula Opaque
                -> Formula Opaque
                -> Bool
prop_rewriteOrd pos t s1 s2 = (s1 > s2) == (replace pos t s1 > replace pos t s2)

replace :: Int -> Formula Opaque -> Formula Opaque -> Formula Opaque
replace pos (F f) (F g) = F $ rep pos f g
  where rep :: Int -> NNF_Formula a -> NNF_Formula Opaque -> NNF_Formula Opaque
        rep 0  _             t = t
        rep _  NNF.Top       t = t
        rep _  NNF.Nom{}     t = t
        rep _  NNF.Prop{}    t = t
        rep _  NNF.SVar{}    t = t
        rep _  NNF.NegTop    t = t
        rep _  NNF.NegNom{}  t = t
        rep _  NNF.NegProp{} t = t
        rep _  NNF.NegSVar{} t = t
        rep n (NNF.At  i s)  t = NNF.Opaque $ NNF.At  i $ rep (n `div` 2) s t
        rep n (NNF.Atv x s)  t = NNF.Opaque $ NNF.Atv x $ rep (n `div` 2) s t
        rep n (NNF.Diam r s) t = NNF.Opaque $ NNF.Diam r $ rep (n `div` 2) s t
        rep n (NNF.Box  r s) t = NNF.Opaque $ NNF.Diam r $ rep (n `div` 2) s t
        rep n (NNF.Down x s) t = NNF.Opaque $ NNF.Down x $ rep (n `div` 2) s t
        rep n (NNF.Opaque s) t = rep n s t
        rep n (NNF.Disj fs)  t = NNF.Opaque $ NNF.Disj $ rep_list n fs t
        rep n (NNF.Conj fs)  t = NNF.Opaque $ NNF.Conj $ rep_list n fs t
        --
        rep_list n fs t = concat [first, [rep n' t_p t], rest]
            where (n', p)          = n `divMod` length fs
                  (first,t_p:rest) = splitAt p $ map NNF.opaque fs


prop_admOrd_A2 :: AtFormula -> Bool
prop_admOrd_A2 f = case specialize f of
                       AtNom{} -> True
                       _       -> compareF (subf f) (label f) == GT

prop_admOrd_A3 :: AtFormula -> AtFormula -> Bool
prop_admOrd_A3 f1 f2 = case compareF (subf f1) (subf f2) of
                        EQ  -> True
                        neq -> neq == compareF f1 f2

prop_admOrd_A4 :: Formula (Diam Nom) -> Property
prop_admOrd_A4 dn = forAll containing_box_nom $ \f -> compareF f dn == GT
    where containing_box_nom :: Gen (Formula  Opaque)
          containing_box_nom = try_size (100 :: Int)
          --
          try_size t = do f <- arbitrary
                          if contains_box_nom (unNNF f)
                            then return f
                            else if (t == 0)
                                  then sized $ \s -> resize (s+1) (try_size 100)
                                  else try_size (t-1)
          --
          contains_box_nom (F.Box _ (F.Nom _)) = True
          contains_box_nom other               = F.composeFold False
                                                               (||)
                                                               contains_box_nom
                                                               other

prop_admOrd_A5 :: Formula (Box Nom) -> Formula (Diam Nom) -> Bool
prop_admOrd_A5 f1 f2 = compareF f1 f2 == GT


prop_killNom_kills :: NomSym -> NomSym -> Formula Opaque -> Bool
prop_killNom_kills i j f =  (not $ i `Set.member` noms_f)
                             || (j `Set.member` noms_f'
                                 && (i `Set.member` noms_j
                                     || (not $ i `Set.member` noms_f')))
    where noms_f  = nomSymbols . getSignature $ f
          noms_f' = nomSymbols . getSignature $ killNom i j f
          noms_j  = nomSymbols . getSignature $ nom j

unit_tests :: UnitTest
unit_tests = [
    ("read/show - PropSymbol",        runTest prop_read_PropSym),
    ("read/show - NomSymbol",         runTest prop_read_NomSym),
    ("read/show - RelSymbol",         runTest prop_read_RelSym),
    ("read/show - VarSymbol",         runTest prop_read_VarSym),
    ("read/show - F Opaque",          runTest prop_read_Opaque),
    ("read/show - F (At Nom Opaque)", runTest prop_read_AtNomOpaque),
    --
    ("ord trichotomy    - NomSymbol", runTest prop_ord_trichotomy_NomSym),
    ("ord irreflexive   - NomSymbol", runTest prop_ord_irreflexive_NomSym),
    ("ord antisymmetric - NomSymbol", runTest prop_ord_antisymmetric_NomSym),
    ("ord transitive    - NomSymbol", runTest prop_ord_transitive_NomSym),
    ("total order - RelSymbol",       runTest prop_ord_isTotalOrder_RelSym),
    ("transitive  - RelSymbol",       runTest prop_ord_transitive_RelSym),
    --
    ("trichotomy - Formula",          runTest prop_trichotomy_Opaque),
    ("irreflexive - Formula",         runTest prop_irreflexive_Opaque),
    ("antisymmetric - Formula",       runTest prop_antisymmetric_Opaque),
    ("transitive - Formula",          runTest prop_transitive_Opaque),
    ("subformula property",           runTest prop_subformulaProperty),
    ("rewrite ordering",              runTest prop_rewriteOrd),
    ("adm ord A2",                    runTest prop_admOrd_A2),
    ("adm ord A3",                    runTest prop_admOrd_A3),
    ("adm ord A4",                    runTest prop_admOrd_A4),
    ("adm ord A5",                    runTest prop_admOrd_A5),
    --
    ("killNom removes in to_nom",     runTest prop_killNom_kills)
  ]
