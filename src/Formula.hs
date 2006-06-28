
----------------------------------------------------
--                                                --
-- Formula.hs:                                    --
-- Formula data type, orders for lpo, normal      --
-- form and show functions.                       --
--                                                --
----------------------------------------------------

{-
Copyright (C) HyLoRes 2002-2006
Carlos Areces     - areces@loria.fr      - http://www.loria.fr/~areces
Daniel Gorin      - dgorin@dc.uba.ar
Juan Heguiabehere - juanh@inf.unibz.it - http://www.inf.unibz.it/~juanh/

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

module Formula (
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
    formulaDepth, removeModality, modality, removePrefix, prefix, targetNom, relation,
    formulaSize, splitDia, boxConsequent, arrConsequent, replaceNom, replaceVar,
    hasNom, admOrdCmp,

    -- QuickCheck generators
    atFormula, atFormulaList
) where

import Test.QuickCheck(Arbitrary(..), Gen, oneof, elements, sized)

import Data.List(foldl')

import Control.Monad(guard, liftM, liftM2)

{- Imported Own Modules -}
import FormulaFamily(FormulaFamily(..))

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

{- During LPO computation, we'll think of [r]F as a formula [](r,F). Since r is not a
   proper formula, we use FormulaArg to treat all formula arguments in a uniform way -}
data FormulaArg = F Formula
                | R Int
  deriving (Eq, Show)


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

{-
  precedenceCmp: Given

  - a formula argument s
  - a formula argument t

compares the outermost symbol of s and t. This function defines the
precedence between atomic symbols that lpo will use.

This precedence establishes that: @ > - > ^ > v > down > [-] > [] > Pi > <-> > <> > Rj > Xk > Nl > T
-}

precedenceCmp :: FormulaArg -> FormulaArg -> Ordering

precedenceCmp (F (At _ _))        (F (At _ _))        = EQ
precedenceCmp (F (At _ _))        (F (Atv _ _))       = EQ
precedenceCmp (F (Atv _ _))       (F (At _ _))        = EQ
precedenceCmp (F (Atv _ _))       (F (Atv _ _))       = EQ
precedenceCmp (F (At _ _))         _                  = GT
precedenceCmp (F (Atv _ _))        _                  = GT
precedenceCmp  _                  (F (At _ _))        = LT
precedenceCmp  _                  (F (Atv _ _))       = LT

precedenceCmp (F (NegLit _))      (F (NegLit _))      = EQ
precedenceCmp (F (NegLit _))       _                  = GT
precedenceCmp  _                  (F (NegLit _))      = LT

precedenceCmp (F (Con _))         (F (Con _))         = EQ
precedenceCmp (F (Con _))          _                  = GT
precedenceCmp  _                  (F (Con _))         = LT

precedenceCmp (F (Dis _))         (F (Dis _))         = EQ
precedenceCmp (F (Dis _))          _                  = GT
precedenceCmp  _                  (F (Dis _))         = LT

precedenceCmp (F (Down _ _))      (F (Down _ _))      = EQ
precedenceCmp (F (Down _ _))       _                  = GT
precedenceCmp  _                  (F (Down _ _))      = LT

precedenceCmp (F (BoxInv _ _))    (F (BoxInv _ _))    = EQ
precedenceCmp (F (BoxInv _ _))     _                  = GT
precedenceCmp  _                  (F (BoxInv _ _))    = LT

precedenceCmp (F (Box _ _))       (F (Box _ _))       = EQ
precedenceCmp (F (Box _ _))        _                  = GT
precedenceCmp  _                  (F (Box _ _))       = LT

precedenceCmp (F (PosLit (P p1))) (F (PosLit (P p2))) = compare p1 p2
precedenceCmp (F (PosLit (P _)))   _                  = GT
precedenceCmp  _                  (F (PosLit (P _)))  = LT

precedenceCmp (F (DiaInv _ _))    (F (DiaInv _ _))    = EQ
precedenceCmp (F (DiaInv _ _))     _                  = GT
precedenceCmp  _                  (F (DiaInv _ _))    = LT

precedenceCmp (F (Dia _ _))       (F (Dia _ _))       = EQ
precedenceCmp (F (Dia _ _))        _                  = GT
precedenceCmp  _                  (F (Dia _ _))       = LT

precedenceCmp (R r1)              (R r2)              = compare r1 r2
precedenceCmp (R _)                _                  = GT
precedenceCmp  _                  (R _)               = LT

precedenceCmp (F (PosLit (V v1))) (F (PosLit (V v2))) = compare v1 v2
precedenceCmp (F (PosLit (V _)))   _                  = GT
precedenceCmp  _                  (F (PosLit (V _)))  = LT

precedenceCmp (F (PosLit (N n1))) (F (PosLit (N n2))) = precedenceNomCmp n1 n2
precedenceCmp (F (PosLit (N _)))   _                  = GT
precedenceCmp  _                  (F (PosLit (N _)))  = LT

precedenceCmp (F (PosLit Taut))   (F (PosLit Taut))   = EQ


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
             | (f1 == f2)      = EQ
             | (weightCmp == EQ) = lpo (F f1) (F f2)
             | otherwise       = weightCmp
                where weightCmp = compare (weight f1) (weight f2)


{-
  lpo : Given

  - a FormulaArg s (i.e. a formula or a relation symbol)
  - a FormulaArg t

returns the lpo comparison of s and t, using precedenceCmp as the symbol
precedence. s and t are assumed to be different formulas
 -}
lpo :: FormulaArg -> FormulaArg -> Ordering
lpo s t = if (isGTLpo s t) then GT else LT


{-
  isGTLpo : Given

  - a FormulaArg s (i.e. a formula or a relation symbol)
  - a FormulaArg t

returns True iff s is greater than t, according to lpo and using precedenceCmp
as the symbol precedence. s and t are assumed to be different formulas
 -}

isGTLpo :: FormulaArg -> FormulaArg -> Bool

isGTLpo s t | outerCmp == GT = s `isGreaterThanAll` tk || existsGreaterEqualLpo sj t
            | outerCmp == EQ = isGTLpoComplex s sj tk || existsGreaterEqualLpo sj t
            | otherwise      = existsGreaterEqualLpo sj t
               where sj       = getFormArgs s
                     tk       = getFormArgs t
                     outerCmp = precedenceCmp s t

{-
  isGreaterThanAll : Given

  - a FormulaArg s
  - a list of FormulaArgs tk

returns True iff s is greater (according to lpo) than all the elements in tk
 -}
isGreaterThanAll :: FormulaArg -> [FormulaArg] -> Bool
isGreaterThanAll s tk = all ((GT ==).(lpo s)) tk


{-
  isGTLpoComplex : Given

  - a FormulaArg s
  - a list of FormulaArgs ss (which should be the list of arguments of s)
  - a list of FormulaArgs tt

returns True iff ss is of the form [f1, f2,...fn, g] ++ ss', tt is of the
form [f1, f2,...fn, h] ++ tt', g >lpo h and s >lpo ti for all ti in tt
 -}
isGTLpoComplex :: FormulaArg -> [FormulaArg] -> [FormulaArg] -> Bool

isGTLpoComplex _ []  _ = False
isGTLpoComplex _ _  [] = True
isGTLpoComplex s (sj:ss) (tj:tt) | (sj == tj) = isGTLpoComplex s ss tt
                                 | ((lpo sj tj) == GT) = s `isGreaterThanAll` tt
                                 | otherwise = False


{-
  existsGreaterEqualLpo : Given

  - a list FormulaArgs sj
  - a FormulaArg t

returns True iff there is a formula in sj that is greater or equal
(according to lpo) than t
 -}
existsGreaterEqualLpo :: [FormulaArg] -> FormulaArg -> Bool
existsGreaterEqualLpo sj t = any ((GT /=) . (lpo t)) sj


{-
 getFormArgs: Given

 - a FormulaArg f

 returns the list of arguments of the main operator in f. Note that @(x,f) (for x a variable
 or a nominal) returns [f, x]; this is required by the order definition.
 -}
getFormArgs:: FormulaArg -> [FormulaArg]

getFormArgs (R _)            = []
getFormArgs (F (PosLit _))   = []
getFormArgs (F (NegLit a))   = [(F (PosLit a))]
getFormArgs (F (Con fl))     = [(F f) | f <- fl]
getFormArgs (F (Dis fl))     = [(F f) | f <- fl]
getFormArgs (F (At n f))     = [(F f), (F (nom n))]
getFormArgs (F (Atv v f))    = [(F f), (F (var v))]
getFormArgs (F (Down v f))   = [(F (var v)), (F f)]
getFormArgs (F (Box r f))    = [(R r), (F f)]
getFormArgs (F (BoxInv r f)) = [(R r), (F f)]
getFormArgs (F (Dia r f))    = [(R r), (F f)]
getFormArgs (F (DiaInv r f)) = [(R r), (F f)]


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
weight (PosLit (P _)) = 3
weight (PosLit  _)    = 1
weight (NegLit (P _)) = 4
weight (NegLit  _)    = 2
weight (Con l)        = foldl' (flip $ (+) . weight) 1 l
weight (Dis l)        = foldl' (flip $ (+) . weight) 1 l
weight (At _n f)       = (weight f) + 2
weight (Atv _ f)      = (weight f) + 2
weight (Down _ f)     = (weight f) + 2
weight (Box _ f)      = (weight f) + 2
weight (BoxInv _ f)   = (weight f) + 2
weight (Dia _ f)      = (weight f) + 2
weight (DiaInv _ f)   = (weight f) + 2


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