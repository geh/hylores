{-# OPTIONS_GHC -fglasgow-exts #-}
----------------------------------------------------
--                                                --
-- HyLoRes.Formula:                               --
-- Formula data type, orders for lpo, normal      --
-- form and show functions.                       --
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

module HyLoRes.Formula (
    -- types
    Formula, Nominal, NomId, Var, Prop, Rel,

    -- Families
    FormulaFamily(..), family, familyIs,

    -- nominals
    inputNom, level, isInputNom, toNom, invToNom,

    -- formula constructors
    taut, prop, var, nom,
    box, boxInv, diamond, diamondInv,
    at,
    atv, down,
    conj, disj, neg,

    -- Show
    show,

    -- Own
    listAtCon, listAtDis,
    isComplementaryLiteralOf, countAtoms,
    formulaDepth, removeModality, modality, removePrefix, prefix, targetNom, relation, proposition,
    formulaSize, splitDia, boxConsequent, arrConsequent, replaceNom, replaceVar,
    hasNom, admOrdCmp, admOrdGT,

    -- QuickCheck generators and properties
    atFormula, atFormulaList, prop_compareWeightIsCorrect
) where

import Test.QuickCheck(Arbitrary(..), Gen, oneof, elements, sized)

import Data.List(foldl')

import Control.Monad(guard, liftM, liftM2)

{- Imported Own Modules -}
import HyLoRes.Formula.Family(FormulaFamily(..))
import HyLoRes.Util.LPO(Term(..), TermStruct(..), lpo_gt_4)

type NomId  = Int
type Var  = Int
type Prop = Int
type Rel  = Int
type Level = Int

{- Nominals are split in "Input-Nominals" (N_i) and "Calculus-Nominals" (N_c) -}
data Nominal = Ni NomId |
               Nc Level Formula
  deriving(Eq, Ord)

data Atom = Taut
          | N Nominal
          | P Prop
          | V Var
  deriving(Eq, Ord)

{- Only formulas in negated normal form can be built with these constructors -}
data Formula
     = PosLit Atom
     | NegLit Atom
     | Con   [Formula]
     | Dis   [Formula]
     | At     Nominal Formula
     | Atv    Var     Formula
     | Down   Var     Formula
     | Box    Rel     Formula
     | BoxInv Rel     Formula
     | Dia    Rel     Formula
     | DiaInv Rel     Formula
  deriving (Eq, Ord)

{- Operations for nominals -}

inputNom :: NomId -> Nominal
inputNom n = Ni n

isInputNom :: Nominal -> Bool
isInputNom (Ni _) = True
isInputNom  _     = False

level :: Nominal -> Level
level (Ni _)   = 0
level (Nc l _) = l

toNom :: Formula -> Nominal
toNom f@(At (Ni _)   (Dia _ _))    = Nc 1 f
toNom f@(At (Ni _)   (DiaInv _ _)) = Nc 1 f
toNom f@(At (Nc l _) (Dia _ _))    = Nc (l+1) f
toNom f@(At (Nc l _) (DiaInv _ _)) = Nc (l+1) f
toNom f                            = error $ "Invalid operation: toNom(" ++ show f ++ ")!!"

invToNom :: Nominal -> Formula
invToNom (Nc _ f) = f
invToNom n        = error $ "Invalid operation: invToNom(" ++ show n ++ ")!!"

{- Public constructors for formulas -}

{- Atoms -}
taut :: Formula
prop :: Prop -> Formula
var  :: Var -> Formula
nom  :: Nominal -> Formula


taut   = PosLit Taut
prop p = PosLit (P p)
var  v = PosLit (V v)
nom  n = PosLit (N n)


{- Modalities -}
box, boxInv, diamond, diamondInv:: Rel -> Formula -> Formula

box        = Box
boxInv     = BoxInv
diamond    = Dia
diamondInv = DiaInv

{- Hybrid operators -}
at             :: Nominal -> Formula -> Formula
atv, down      :: Var -> Formula -> Formula

at  _  f@(At _ _)    = f
at  n (PosLit (N m)) = if (precedenceNomCmp n m == GT)
                        then (At n (PosLit (N m)))
                        else (At m (PosLit (N n)))
at  n (NegLit (N m)) = if (precedenceNomCmp n m == GT)
                        then (At n (NegLit (N m)))
                        else (At m (NegLit (N n)))
at  n  (DiaInv r (PosLit (N m)))  = At m (Dia r (PosLit (N n)))
at  n  f             = At n f
atv n  f             = Atv n f

down n f   = Down n f


{- Conjunction and disjunction -}

conj, disj :: Formula -> Formula -> Formula

{- conjunctions and disjunctions are sorted to obtain a normal representation -}
conj    (Con xs) (Con ys) = Con (mergeAndNub xs ys)
conj     f     c@(Con  _) = conj c f
conj c@(Con xs)   f
    | isTrue f            = c
    | isFalse f           = neg taut
    | otherwise           = Con (insertAndNub f xs)
conj     f        f'
    | isTrue f            = f'
    | isFalse f           = neg taut
    | isTrue f'           = f
    | isFalse f'          = neg taut
    | otherwise           = skipSingleton Con (sortAndNub2 f f')

disj   (Dis xs)   (Dis ys) = Dis (mergeAndNub xs ys)
disj    f       c@(Dis  _) = disj c f
disj c@(Dis xs)    f
    | isTrue f             = taut
    | isFalse f            = c
    | otherwise            = Dis (insertAndNub f xs)
disj    f          f'
    | isTrue f             = taut
    | isFalse f            = f'
    | isTrue f'            = taut
    | isFalse f'           = f
    | otherwise            = skipSingleton Dis (sortAndNub2 f f')

skipSingleton :: ([Formula] -> Formula) -> [Formula] -> Formula
skipSingleton _ [x] = x
skipSingleton c xs  = c xs

mergeAndNub :: [Formula] -> [Formula] -> [Formula]
mergeAndNub xs         []         = xs
mergeAndNub []         ys         = ys
mergeAndNub xs@(x:xs') ys@(y:ys') = case compare x y of
                                      LT -> x:mergeAndNub xs' ys
                                      EQ -> x:mergeAndNub xs' ys'
                                      GT -> y:mergeAndNub xs  ys'

insertAndNub :: Formula -> [Formula] -> [Formula]
insertAndNub x []         = [x]
insertAndNub x ys@(y:ys') = case compare x y of
                              LT -> x:ys
                              EQ -> ys
                              GT -> y:insertAndNub x ys'


sortAndNub2 :: Formula -> Formula -> [Formula]
sortAndNub2 x y = case compare x y of
                    LT -> [x,y]
                    EQ -> [x]
                    GT -> [y,x]

{- Negation -}
neg :: Formula -> Formula

neg (PosLit a)   = (NegLit a)
neg (NegLit a)   = (PosLit a)
neg (Con l)      = Dis (map neg l)
neg (Dis l)      = Con (map neg l)
neg (At n f)     = at n (neg f)
neg (Atv v f)    = Atv v (neg f)
neg (Down v f)   = Down v (neg f)
neg (Box r f)    = Dia r (neg f)
neg (BoxInv r f) = DiaInv r (neg f)
neg (Dia r f)    = Box r (neg f)
neg (DiaInv r f) = BoxInv r (neg f)


{- Admissible ordering for formulas -}

data FormulaSymbols = SymTaut
                    | SymNom  Nominal
                    | SymProp Prop
                    | SymVar  Var
                    | SymNeg
                    | SymCon  Int
                    | SymDis  Int
                    | SymAt
                    | SymDown
                    | SymRel  Rel
                    | SymBox
                    | SymBoxInv
                    | SymDia
                    | SymDiaInv
                    deriving Eq

instance Ord FormulaSymbols where
    -- This is the precedence used in LPO:
    -- @ > - > ^ > v > down > [-] > [] > Pi > <-> > <> > Rj > Xk > Nl > T
    compare  SymAt        SymAt       = EQ
    compare  SymAt        _           = GT
    compare  _            SymAt       = LT
    --
    compare  SymNeg       SymNeg      = EQ
    compare  SymNeg       _           = GT
    compare  _            SymNeg      = LT
    --
    compare (SymCon n)   (SymCon m)   = compare n m
    compare (SymCon _)    _           = GT
    compare  _           (SymCon _)   = LT
    --
    compare (SymDis n)   (SymDis m)   = compare n m
    compare (SymDis _)    _           = GT
    compare  _           (SymDis _)   = LT
    --
    compare  SymDown      SymDown     = EQ
    compare  SymDown      _           = GT
    compare  _            SymDown     = LT
    --
    compare  SymBoxInv    SymBoxInv   = EQ
    compare  SymBoxInv    _           = GT
    compare  _            SymBoxInv   = LT
    --
    compare  SymBox       SymBox      = EQ
    compare  SymBox       _           = GT
    compare  _            SymBox      = LT
    --
    compare (SymProp p1) (SymProp p2) = compare p1 p2
    compare (SymProp _)   _           = GT
    compare  _           (SymProp _)  = LT
    --
    compare  SymDiaInv    SymDiaInv   = EQ
    compare  SymDiaInv    _           = GT
    compare  _            SymDiaInv   = LT
    --
    compare  SymDia       SymDia      = EQ
    compare  SymDia       _           = GT
    compare  _            SymDia      = LT
    --
    compare (SymRel r1)  (SymRel r2)  = compare r1 r2
    compare (SymRel _)    _           = GT
    compare  _           (SymRel _)   = LT
    --
    compare (SymVar v1)  (SymVar v2)  = compare v1 v2
    compare (SymVar _)    _           = GT
    compare  _           (SymVar _)   = LT
    --
    compare (SymNom n1)  (SymNom n2)  = precedenceNomCmp n1 n2
    compare (SymNom _)    _           = GT
    compare  _           (SymNom _)   = LT
    --
    compare  SymTaut      SymTaut     = EQ

instance TermStruct Formula FormulaSymbols where
    asTerm (PosLit Taut)  = Term SymTaut     []
    asTerm (PosLit (N n)) = Term (SymNom  n) []
    asTerm (PosLit (P p)) = Term (SymProp p) []
    asTerm (PosLit (V v)) = Term (SymVar  v) []
    --
    asTerm (NegLit Taut)  = Term SymNeg [Term  SymTaut    []]
    asTerm (NegLit (N n)) = Term SymNeg [Term (SymNom n)  []]
    asTerm (NegLit (P p)) = Term SymNeg [Term (SymProp p) []]
    asTerm (NegLit (V v)) = Term SymNeg [Term (SymVar v)  []]
    --
    asTerm (Con fs)       = Term (SymCon $ length fs) (map asTerm fs)
    asTerm (Dis fs)       = Term (SymDis $ length fs) (map asTerm fs)
    --
    -- observe that when turning @_aF to a term structure,
    -- the nominal (or var) must be the second argument
    asTerm (At  n f)      = Term SymAt [asTerm f, asTerm (nom n)]
    asTerm (Atv v f)      = Term SymAt [asTerm f, asTerm (var v)]
    --
    asTerm (Down v f)     = Term SymDown [asTerm (var v), asTerm f]
    --
    asTerm (Box    r f)   = Term SymBox    [Term (SymRel r) [], asTerm f]
    asTerm (BoxInv r f)   = Term SymBoxInv [Term (SymRel r) [], asTerm f]
    asTerm (Dia    r f)   = Term SymDia    [Term (SymRel r) [], asTerm f]
    asTerm (DiaInv r f)   = Term SymDiaInv [Term (SymRel r) [], asTerm f]

{-
  In order to guarantee termination, we must check that deeper nominals
  are always the greatest in the order. On the other hand, if we have
  two nominals on the same level, the greatest must be the one whose
  associated formula is the greatest (this is to guarantee i > j iff
  tonom(@_i<r>A) > tonom(@_j<r>A))
-}
precedenceNomCmp :: Nominal -> Nominal -> Ordering
precedenceNomCmp (Ni id1)   (Ni id2)   = compare id1 id2
precedenceNomCmp (Ni _)     (Nc _ _)   = LT
precedenceNomCmp (Nc _ _)   (Ni _)     = GT
precedenceNomCmp (Nc l1 f1) (Nc l2 f2) = if ( levelCmp == EQ )
                                         then admOrdCmp f1 f2
                                         else levelCmp
                               where levelCmp = compare l1 l2

{-
  admOrdCmp: Comparison based on an admissible ordering
-}

admOrdCmp :: Formula -> Formula -> Ordering
admOrdCmp f1 f2
             | f1 == f2        = EQ
             | weightCmp == EQ = if f1 `admOrdGT` f2 then GT else LT
             | otherwise       = weightCmp
                where weightCmp = compareWeight f1 f2

admOrdGT :: Formula -> Formula -> Bool
admOrdGT = lpo_gt_4


instance Show Nominal where
  show (Ni i)  = "N" ++ (show i)
  show (Nc _ f) = "N_{" ++ (show f) ++ "}"

instance Show Atom where
  show (Taut)  = "T"
  show (V v)   = "X" ++ (show v)
  show (N n)   = show n
  show (P p)   = "P" ++ (show p)

{- show: Given

   - a formula f

returns a string corresponding to the formula
-}

instance Show Formula where
  show (PosLit a)   = show a
  show (NegLit a)   = "-" ++ (show a)
  show (Con tl)     = "(" ++ (showInfixOp " & " tl) ++ ")"
  show (Dis tl)     = "(" ++ (showInfixOp " | " tl) ++ ")"
  show (At n f)     = "(" ++ (show (nom n)) ++ ": " ++ (show f) ++ ")"
  show (Atv v f)    = "(" ++ (show (var v)) ++ ": " ++ (show f) ++ ")"
  show (Box r f)    = "[R" ++ (show r) ++ "]" ++ (show f)
  show (BoxInv r f) = "[R" ++ (show r) ++ "-]" ++ (show f)
  show (Dia r f)    = "<R" ++ (show r) ++ ">" ++ (show f)
  show (DiaInv r f) = "<R" ++ (show r) ++ "->" ++ (show f)
  show (Down v f)   = "Down(" ++ (show (var v)) ++ ", " ++ (show f) ++ ")"


{- showInfixOp: Given

   - a string for an infix operator
   - a list of formulas corresponding to n succesive
     applications of the infix operator

  returns a string for that formula
-}

showInfixOp :: String -> [Formula] -> String

showInfixOp _ []            = ""
showInfixOp op (h1:(h2:tl)) = (show h1) ++ op ++ (showInfixOp op (h2:tl))
showInfixOp _ [h]           = show h


{- listAtCon: Given

  - an @_n CON f_i formula

  returns the list [@_n f_i] where all the formulas under the
  conjunction have been moved to the @_n position
-}
listAtCon :: Formula -> [Formula]
listAtCon (At n (Con l)) = [(at n x) | x <- l]
listAtCon f              = error $ "listAtCon: Not an @-conjunction! (" ++ show f ++ ")"


{- listAtDis: Given

  - an @_n Dis f_i formula

  returns the list [@_n f_i] where all the formulas under the
  disjunction have been moved to the @_n position
-}
listAtDis :: Formula -> [Formula]
listAtDis (At n (Dis l)) = [(at n x) | x <- l]
listAtDis f              = error $ "listAtDis: Not an @-disjunction! (" ++ show f ++ ")"

family :: Formula -> FormulaFamily
family (At _ (PosLit  Taut))            = TrivTrue
family (At _ (NegLit  Taut))            = TrivFalse
family (At n (PosLit (N m)))            = if n == m then TrivTrue else Eqnm
family (At n (NegLit (N m)))            = if n == m then TrivFalse else Neqnm
family (At _ (PosLit (P _)))            = AtnP
family (At _ (NegLit (P _)))            = AtnNotP
family (At _ (Dia _ (PosLit (N _))))    = Relnm
family (At _ (Dia _ _))                 = AtnDiaF
family (At _ (DiaInv _ (PosLit (N _)))) = RelInvnm
family (At _ (DiaInv _ _))              = AtnDiaInvF
family (At _ (Box _ _))                 = AtnBoxF
family (At _ (BoxInv _ _))              = AtnBoxInvF
family (At _ (Down _ _))                = AtnDownF
family (At _ (Dis _))                   = AtnDisjF
family (At _ (Con _))                   = AtnConjF
family  f                               = error $ "Formula without family! '" ++ (show f) ++ "'"

familyIs :: FormulaFamily -> Formula -> Bool
familyIs fam = (fam ==) . family

{- isTrue: Given

  - a formula f

  returns True iff f is Taut, or is of the form @_n n or @_n Taut
-}
isTrue :: Formula -> Bool
isTrue (At n (PosLit (N m))) = (n==m)
isTrue (At _ (PosLit Taut))  = True
isTrue (PosLit Taut)         = True
isTrue  _                    = False


{- isFalse: Given

  - a formula f

  returns True iff f is -Taut, or is of the form @_n -n or @_n -Taut
-}
isFalse :: Formula -> Bool
isFalse (At n (NegLit (N m))) = (n==m)
isFalse (At _ (NegLit Taut))  = True
isFalse (NegLit Taut)         = True
isFalse  _                    = False


{- isComplementaryLiteralOf: Given

  - a @-formula f
  - a @-formula g

  returns True iff f is of the form @_n -a and g is of the form @_n a or
  viceversa. The name of this function makes more sense when used as an
  infix operator :)
-}
isComplementaryLiteralOf :: Formula -> Formula -> Bool
isComplementaryLiteralOf (At n (NegLit a)) (At n' (PosLit a')) = (n == n') && (a == a')
isComplementaryLiteralOf (At n (PosLit a)) (At n' (NegLit a')) = (n == n') && (a == a')
isComplementaryLiteralOf  _                 _                  = False

{- countAtoms: Given

  - a formula f

  returns the number of (not necessarily distinct) atoms in f, excluding Taut
-}
countAtoms :: Formula -> Int
countAtoms (PosLit Taut) = 0
countAtoms (PosLit _)    = 1
countAtoms (NegLit Taut) = 0
countAtoms (NegLit _)    = 1
countAtoms (Con l)       = foldl' (flip $ (+) . countAtoms) 0 l
countAtoms (Dis l)       = foldl' (flip $ (+) . countAtoms) 0 l
countAtoms (At _ f)      = countAtoms f
countAtoms (Atv _ f)     = countAtoms f
countAtoms (Down _ f)    = countAtoms f
countAtoms (Box _ f)     = countAtoms f
countAtoms (BoxInv _ f)  = countAtoms f
countAtoms (Dia _ f)     = countAtoms f
countAtoms (DiaInv _ f)  = countAtoms f

{- formulaDepth: Given

  - a formula f

  returns the modal depth of f.
-}
formulaDepth :: Formula -> Int
formulaDepth (PosLit _)   = 0
formulaDepth (NegLit _)   = 0
formulaDepth (Con l)      = maximum (map formulaDepth l)
formulaDepth (Dis l)      = maximum (map formulaDepth l)
formulaDepth (At _ f)     = formulaDepth f
formulaDepth (Atv _ f)    = formulaDepth f
formulaDepth (Down _ f)   = formulaDepth f
formulaDepth (Box _ f)    = (formulaDepth f) + 1
formulaDepth (BoxInv _ f) = (formulaDepth f) + 1
formulaDepth (Dia _ f)    = (formulaDepth f) + 1
formulaDepth (DiaInv _ f) = (formulaDepth f) + 1


{- formulaSize: Given

  - a formula f

  returns the number of operators (symbols) in f.
-}
formulaSize :: Formula -> Int
formulaSize (PosLit _)   = 1
formulaSize (NegLit _)   = 2
formulaSize (Con l)      = foldl' (flip $ (+) . formulaSize) 1 l
formulaSize (Dis l)      = foldl' (flip $ (+) . formulaSize) 1 l
formulaSize (At _ f)     = (formulaSize f) + 2
formulaSize (Atv _ f)    = (formulaSize f) + 2
formulaSize (Down _ f)   = (formulaSize f) + 2
formulaSize (Box _ f)    = (formulaSize f) + 2
formulaSize (BoxInv _ f) = (formulaSize f) + 2
formulaSize (Dia _ f)    = (formulaSize f) + 2
formulaSize (DiaInv _ f) = (formulaSize f) + 2


weight :: Formula -> Int
weight = sum . listOfWeights

compareWeight :: Formula -> Formula -> Ordering
compareWeight f1 f2 = compareSumFrom 0 (listOfWeights f1) 0 (listOfWeights f2)
    where compareSumFrom n  []    m  []    = compare n m
          compareSumFrom n  []    m (y:ys) = if n < m then LT else compareSumFrom   n   [] (m+y) ys
          compareSumFrom n (x:xs) m  []    = if n > m then GT else compareSumFrom (n+x) xs   m   []
          compareSumFrom n (x:xs) m (y:ys) = compareSumFrom (n+x) xs (m+y) ys


listOfWeights :: Formula -> [Int]
listOfWeights (PosLit (P _)) = [3]
listOfWeights (PosLit  _)    = [1]
listOfWeights (NegLit (P _)) = [4]
listOfWeights (NegLit  _)    = [2]
listOfWeights (Con l)        = 1 : concatMap listOfWeights l
listOfWeights (Dis l)        = 1 : concatMap listOfWeights l
listOfWeights (At _n f)      = 2 : listOfWeights f
listOfWeights (Atv _ f)      = 2 : listOfWeights f
listOfWeights (Down _ f)     = 2 : listOfWeights f
listOfWeights (Box _ f)      = 2 : listOfWeights f
listOfWeights (BoxInv _ f)   = 2 : listOfWeights f
listOfWeights (Dia _ f)      = 2 : listOfWeights f
listOfWeights (DiaInv _ f)   = 2 : listOfWeights f


{- removeModality: Given

  - a formula of the form <r>f, <r->f, [r]f or [r-]f

  returns f
-}
removeModality :: Formula -> Formula
removeModality (Dia _ f)    = f
removeModality (DiaInv _ f) = f
removeModality (Box _ f)    = f
removeModality (BoxInv _ f) = f
removeModality  f           = error $ "removeModality: No modality to remove! (" ++ show f ++ ")"

modality :: Formula -> (Formula -> Formula)
modality (Dia r _)    = diamond r
modality (DiaInv r _) = diamondInv r
modality (Box r _)    = box r
modality (BoxInv r _) = boxInv r
modality  f           = error $ "modality: No modality! (" ++ show f ++ ")"

{- removePrefix: Given

  - a formula f

  if f is of the form @_n f', returns f', otherwise it returns f
-}
removePrefix :: Formula -> Formula
removePrefix (At _ f')  = f'
removePrefix (Atv _ f') = f'
removePrefix  f         = f


{- prefix : Given

  - a formula f

  returns the prefix of f
-}
prefix:: Formula -> Nominal
prefix (At n _) = n
prefix  f       = error $ "prefix: No prefix to remove (" ++ show f ++ ")"


{- targetNom: Given

  - a formula f that is either an equality (@_i j)
    or a relation (@_i<r>j, @_i<r->j)

  returns the target nominal, that is, the nominal that is not the prefix
  (j in both examples)
-}
targetNom :: Formula -> Nominal
targetNom (At _ (PosLit (N j)))            = j
targetNom (At _ (NegLit (N j)))            = j
targetNom (At _ (Dia _ (PosLit (N j))))    = j
targetNom (At _ (DiaInv _ (PosLit (N j)))) = j
targetNom  f                               = error $ "targetNom(" ++ show f ++ "): Invalid operation!"


{- relation: Given

  - a formula of the form <r>f, <r->f, [r] or [r-]f

  returns the relation symbol (r in both examples)
-}
relation :: Formula -> Rel
relation (Dia r _)    = r
relation (DiaInv r _) = r
relation (Box r _)    = r
relation (BoxInv r _) = r
relation  f           = error $ "relation(" ++ show f ++ "): Invalid operation!"

{- proposition: Given

  - a formula of the form p or -p

  returns the proposition symbol (p in both examples)
-}
proposition :: Formula -> Prop
proposition (PosLit (P p)) = p
proposition (NegLit (P p)) = p
proposition f              = error $ "proposition(" ++ show f ++ "): Invalid operation!"

{- splitDia: Given

  - a formula of the form @_i<r>f or @_i<r->f
  - a nominal n

  returns a pair (@_i<r>n, @_n f) or (@_i<r->n, @_n f)
-}
splitDia :: Formula -> Nominal -> (Formula,Formula)
splitDia (At i (Dia    r f)) n = (at i (diamond    r (nom n)), at n f)
splitDia (At i (DiaInv r f)) n = (at i (diamondInv r (nom n)), at n f)
splitDia  f                  _ = error $ "splitDia(" ++ show f ++ "): Invalid operation!"

{- boxConsequent: Given

  - a main formula of the form @_i[r]f or @_i[r-]f
  - an aux formula of the form @_i'<r'>j or @_j<r'->i'

  returns a proper consequent for the box rule, if possible
-}
boxConsequent :: Formula -> Formula -> Maybe Formula
boxConsequent (At i (Box r f))    (At i' (Dia r'    (PosLit (N j))))  = guard (r == r' && i == i') >> (return $ at j f)
boxConsequent (At i (Box r f))    (At j  (DiaInv r' (PosLit (N i')))) = guard (r == r' && i == i') >> (return $ at j f)
boxConsequent (At i (BoxInv r f)) (At j  (Dia r'    (PosLit (N i')))) = guard (r == r' && i == i') >> (return $ at j f)
boxConsequent (At i (BoxInv r f)) (At i' (DiaInv r' (PosLit (N j))))  = guard (r == r' && i == i') >> (return $ at j f)
boxConsequent  f1                  f2                                 = error $ "boxConsequent: Invalid premises! " ++ show (f1, f2)

{- arrConsequent: Given

  - a formula of the form @_n \Down v. f

  returns @_n f' where f' is the result of replacing all the free appearances
  of v by n
-}
arrConsequent :: Formula -> Formula
arrConsequent (At n (Down v f)) = at n (replaceVar v n f)
arrConsequent  f                = error $ "arrConsequent: Invalid premise! (" ++ show f ++ ")"


{- replaceNom: Given

   - two nominals, old and new
   - a formula f

  put new in place of old everywhere in f
-}
replaceNom:: Nominal -> Nominal -> Formula -> Formula
replaceNom old new f@(PosLit (N n)) = if (n == old) then (PosLit (N new)) else f
replaceNom _   _   f@(PosLit _)     = f
replaceNom old new f@(NegLit (N n)) = if (n == old) then (NegLit (N new)) else f
replaceNom _   _   f@(NegLit _)     = f
replaceNom old new (Con l)          = Con (map (replaceNom old new) l)
replaceNom old new (Dis l)          = Dis (map (replaceNom old new) l)
replaceNom old new (At n f)         = if (n == old) then (at new f') else (at n f')
                                      where f' = replaceNom old new f
replaceNom old new (Atv v f)        = Atv v (replaceNom old new f)
replaceNom old new (Box r f)        = Box r (replaceNom old new f)
replaceNom old new (BoxInv r f)     = BoxInv r (replaceNom old new f)
replaceNom old new (Dia r f)        = Dia r (replaceNom old new f)
replaceNom old new (DiaInv r f)     = DiaInv r (replaceNom old new f)
replaceNom old new (Down v f)       = Down v (replaceNom old new f)

{- replaceVar: Given

  - a variable v
  - a nominal n
  - a formula f

  replace all free instances of v by n (also changes Atv's to
  At's if necessary.)
-}
replaceVar :: Var -> Nominal -> Formula -> Formula
replaceVar v1 n  f@(PosLit (V v2)) = if (v1 /= v2) then f else (PosLit (N n))
replaceVar _  _  f@(PosLit _)      = f
replaceVar v1 n  f@(NegLit (V v2)) = if (v1 /= v2) then f else (NegLit (N n))
replaceVar _  _  f@(NegLit _)      = f
replaceVar v  n  (Con l)           = Con (map (replaceVar v n) l)
replaceVar v  n  (Dis l)           = Dis (map (replaceVar v n) l)
replaceVar v  n1 (At n2 f)         = at n2 (replaceVar v n1 f)
replaceVar v1 n  (Atv v2 f)        = if (v1 == v2) then (at n f') else (Atv v2 f')
                                       where f' = replaceVar v1 n f
replaceVar v  n  (Box r f)         = Box r (replaceVar v n f)
replaceVar v  n  (BoxInv r f)      = BoxInv r (replaceVar v n f)
replaceVar v  n  (Dia r f)         = Dia r (replaceVar v n f)
replaceVar v  n  (DiaInv r f)      = DiaInv r (replaceVar v n f)
replaceVar v1 n  f@(Down v2 f')    = if (v1 == v2) then f
                                       else (Down v2 (replaceVar v1 n f'))

{- hasNom: Given

  - a nominal n
  - a formula f

  returns True if n appears anywere in f
-}
hasNom :: Nominal -> Formula -> Bool
hasNom _  (PosLit Taut)   = False
hasNom n1 (PosLit (N n2)) = (n1 == n2)
hasNom _  (PosLit _)      = False
hasNom n1 (NegLit (N n2)) = (n1 == n2)
hasNom _  (NegLit _)      = False
hasNom n  (Con l)         = any (hasNom n) l
hasNom n  (Dis l)         = any (hasNom n) l
hasNom n1 (At n2 f)       = (n1 == n2) || hasNom n1 f
hasNom n  (Atv _ f)       = hasNom n f
hasNom n  (Box _ f)       = hasNom n f
hasNom n  (BoxInv _ f)    = hasNom n f
hasNom n  (Dia _ f)       = hasNom n f
hasNom n  (DiaInv _ f)    = hasNom n f
hasNom n  (Down _ f)      = hasNom n f


-- renameNominalsFormula :: Int -> Map.Map Formula Int -> Formula ->
--                          (Int, Map.Map Formula Int, Formula)
--
-- renameNominalsFormula n f (PosLit (N (Nc l frm))) =
--     let
--        (newn, f', n') = case (Map.lookup frm f)
--                        of Just v  -> (v, f, n)
--                           Nothing -> (n, Map.insert frm n f, (n-1))
--     in (n', f', PosLit (N (Ni newn)))
-- renameNominalsFormula n f frm@(PosLit _) =
--     (n, f, frm)
-- renameNominalsFormula n f (NegLit (N (Nc l frm))) =
--     let
--        (newn, f', n') = case (Map.lookup frm f)
--                        of Just v  -> (v, f, n)
--                           Nothing -> (n, Map.insert frm n f, (n-1))
--     in (n', f', NegLit (N (Ni newn)))
-- renameNominalsFormula n f frm@(NegLit _)
--     = (n, f, frm)
-- renameNominalsFormula n f (Con l)
--     = let (r1, r2, r3) = foldr (\frm -> \ (nb,fb,lb) ->
--                                 let (n', f', frm') = renameNominalsFormula nb fb frm
--                                 in (n', f', frm':lb) )
--                          (n, f, [])
--                          l
--       in (r1, r2, Con r3)
-- renameNominalsFormula n f (Dis l)
--     = let (r1, r2, r3) = foldr (\frm -> \ (nb,fb,lb) ->
--                                 let (n', f', frm') = renameNominalsFormula nb fb frm
--                                 in (n', f', frm':lb) )
--                          (n, f, [])
--                          l
--       in (r1, r2, Dis r3)
-- renameNominalsFormula n f (At (Nc l frm1) frm2) =
--     let
--        (newn, f', n') = case (Map.lookup frm1 f)
--                        of Just v  -> (v, f, n)
--                           Nothing -> (n, Map.insert frm1 n f, (n-1))
--        (n'', f'', frm3) = renameNominalsFormula n' f' frm2
--     in (n'', f'', At (Ni newn) frm3)
-- renameNominalsFormula n f (At nom frm1) =
--     let
--        (n', f', frm2) = renameNominalsFormula n f frm1
--     in (n', f', At nom frm2)
-- renameNominalsFormula n f (Atv v frm1) =
--     let
--        (n', f', frm2) = renameNominalsFormula n f frm1
--     in (n', f', Atv v frm2)
-- renameNominalsFormula n f (Box r frm1) =
--     let
--        (n', f', frm2) = renameNominalsFormula n f frm1
--     in (n', f', Box r frm2)
-- renameNominalsFormula n f (BoxInv r frm1) =
--     let
--        (n', f', frm2) = renameNominalsFormula n f frm1
--     in (n', f', BoxInv r frm2)
-- renameNominalsFormula n f (Dia r frm1) =
--     let
--        (n', f', frm2) = renameNominalsFormula n f frm1
--     in (n', f', Dia r frm2)
-- renameNominalsFormula n f (DiaInv r frm1) =
--     let
--        (n', f', frm2) = renameNominalsFormula n f frm1
--     in (n', f', DiaInv r frm2)
-- renameNominalsFormula n f (Down v frm1) =
--     let
--        (n', f', frm2) = renameNominalsFormula n f frm1
--     in (n', f', Down v frm2)

freeVars :: Formula -> [Var]
freeVars (PosLit (V v)) = [v]
freeVars (PosLit _)     = []
freeVars (NegLit (V v)) = [v]
freeVars (NegLit _)     = []
freeVars (Con l)        = concatMap freeVars l
freeVars (Dis l)        = concatMap freeVars l
freeVars (At _ f)       = freeVars f
freeVars (Atv v f)      = v : freeVars f
freeVars (Box _ f)      = freeVars f
freeVars (BoxInv _ f)   = freeVars f
freeVars (Dia _ f)      = freeVars f
freeVars (DiaInv _ f)   = freeVars f
freeVars (Down v f)     = v : freeVars f

makeSentence :: Formula -> Formula
makeSentence f = foldr down f (freeVars f)

---------------------------------------
-- QuickCheck stuff                   -
---------------------------------------

instance Arbitrary Nominal where
    arbitrary = oneof [liftM inputNom arbitrary,
                       liftM toNom atDiaForm]
        where atDiaForm = do
                            i   <- arbitrary
                            r   <- arbitrary
                            dia <- elements [diamond, diamondInv]
                            f   <- arbitrary
                            return $ at i (dia r f)
    coarbitrary = undefined

instance Arbitrary Formula where
    arbitrary   = liftM makeSentence arbitrary'
        where arbitrary' = oneof [return taut,
                                  liftM prop arbitrary,
                                  liftM var arbitrary,
                                  liftM nom arbitrary,
                                  liftM2 boxInv arbitrary arbitrary',
                                  liftM2 diamond arbitrary arbitrary',
                                  liftM2 diamondInv arbitrary arbitrary',
                                  liftM2 at arbitrary arbitrary',
                                  liftM2 atv arbitrary arbitrary',
                                  liftM2 down arbitrary arbitrary',
                                  liftM2 conj arbitrary' arbitrary',
                                  liftM2 disj arbitrary' arbitrary',
                                  liftM neg arbitrary']
    coarbitrary = undefined

atFormula :: Gen Formula
atFormula = liftM2 at arbitrary arbitrary

atFormulaList :: Gen [Formula]
atFormulaList = sized (\howMany -> sequence $ replicate howMany atFormula)

prop_compareWeightIsCorrect :: Formula -> Formula -> Bool
prop_compareWeightIsCorrect f1 f2 = f1 `compareWeight` f2 == (weight f1) `compare` (weight f2)
