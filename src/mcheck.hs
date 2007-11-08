module Main ( main )

where

import System ( getArgs )

import Control.Applicative ( (<$>) )
import qualified Data.Set as Set

import HyLo.Model ( Model, (|=), newVal, worlds )

import HyLo.Formula.Lexer  ( lexify )
import HyLo.Formula.Parser ( parse )

import HyLoRes.Formula ( NomSymbol, PropSymbol, RelSymbol, HsOrd )
import HyLoRes.Formula.Transformations ( fromSimpleSig )

main :: IO ()
main =
    do args <- getArgs
       case args of
         [mf, ff] -> do let readForms = map fromSimpleSig . parse . lexify
                        m  <-      read <$> readFile mf :: IO M
                        fs <- readForms <$> readFile ff
                        --
                        let ws = Set.toList (worlds m)
                        let g = newVal (head ws)
                        --
                        print $ any (\w -> and [(m,g,w) |= f | f <- fs]) ws
         --
         _        -> putStrLn "Usage: mcheck <model> <formulas>"


type N = NomSymbol  HsOrd
type P = PropSymbol HsOrd
type R = RelSymbol  HsOrd

type M = Model N N P R