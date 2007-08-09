{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Util.Term

where

data Term sym = Term sym [Term sym]

instance Show sym => Show (Term sym) where
    showsPrec _ (Term s []) = shows s
    showsPrec _ (Term s ts) = shows s . showString " " . showList ts

instance Eq sym => Eq (Term sym) where
    (Term f ss) == (Term g ts) = (f, ss) == (g, ts)

sym :: Term s -> s
sym (Term s _) = s

subT :: Term s -> [Term s]
subT (Term _ ss) = ss

class TermStruct t sym | t -> sym where
    asTerm :: t -> Term sym

instance TermStruct (Term sym) sym where
    asTerm = id
