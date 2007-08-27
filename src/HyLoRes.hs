{-# OPTIONS_GHC -fglasgow-exts #-}
----------------------------------------------------
--                                                --
-- HyLoRes:                                       --
-- Main function, checks command line options     --
-- calls the parser and then runs the solver on   --
-- the input.  The file also includes the timing  --
-- routines.                                      --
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

module Main ( main )

where

import System ( getArgs )
import System.CPUTime ( getCPUTime )

import qualified Data.Set as Set

import HyLo.Formula.Lexer ( lexify )
import HyLo.Formula.Parser ( parse )

import HyLo.Signature ( HasSignature(getSignature),
                        merge, emptySignature, nomSymbols )
import qualified HyLo.Signature.Simple as S

import HyLoRes.Util ( commaSeparateHdr )

import HyLoRes.Clause ( Clause(isEmpty) )
import HyLoRes.Clause.BasicClause  ( BasicClause, singletonClause )
import HyLoRes.Clause.SelFunction ( fromSelFuncString )

import HyLoRes.Formula ( IsOrdering, NomSymbol, nnfAtFormula, inputNom )
import HyLoRes.Formula.AdmLPO ( AdmLPO )

import HyLoRes.ModelGen ( HerbrandModel, inducedModel )

import HyLoRes.Core.Monad ( Params(..), runHLR )

import HyLoRes.Statistics ( Statistics, MonadStatistics(getStats) )

import HyLoRes.Core.GivenClauseAlg ( solve, Result(..) )

import HyLoRes.FrontEnd.PrettyPrint ( printUnsat, printSat, printTimeout,
                                      printFinalStats )

import HyLoRes.FrontEnd.CommandLine ( CmdLineParams(..), showHelp,
                                      getConf, initialParams, parseParams,
                                      configureStats )

import HyLoRes.Util.Timeout ( timeout )


{------------------------------------------------------}
{- Main Module ----------------------------------------}
{------------------------------------------------------}

main :: IO ()

main = do hyloresrc <- getConf initialParams
          args      <- getArgs
          let clp = parseParams hyloresrc args
          if ( not $ paramsOk clp )
            then showHelp
            else runWithParams clp

unusedNom :: HasSignature a S.NomSymbol S.PropSymbol S.RelSymbol
          => [a] -> NomSymbol cmp
unusedNom = inputNom . (1 +) . toNomId . maxNom . allNoms
    where allNoms = nomSymbols . foldr merge emptySignature . map getSignature
          maxNom  = maybe 0 (unNomSym . snd) . Set.maxView
          toNomId = fromInteger . toInteger
          unNomSym (S.NomSymbol i) = i


runWithParams :: CmdLineParams -> IO ()
runWithParams clp =
    do start <- getCPUTime
       fstr  <- readFile (filename clp)
       --
       let fs = parse . lexify $ fstr
       --
       let i = unusedNom fs
       let inputClauses = map (singletonClause . nnfAtFormula i) fs
       --
       putStrLn "\nInput:"
       putStr   $ commaSeparateHdr " { " inputClauses
       putStrLn " }\nEnd of input\n"
       --
       if any isEmpty inputClauses
         then putStrLn "The formula is unsatisfiable\nClauses generated: 0"
         else do let params  = P{mustLogState  = logState clp,
                                 mustLogRules  = logRules clp,
                                 clausesOrd    = complexityStr clp,
                                 timeoutVal    = maxtimeout clp,
                                 actModal      = True, -- FIXME
                                 actHybr       = any containsNoms inputClauses}
                 result <- if (maxtimeout clp) /= 0
                             then timeout (maxtimeout clp)
                                          (runHyLoRes inputClauses params clp)
                                          (return (TIMEOUT, Nothing))
                             else (runHyLoRes inputClauses params clp)
                 --
                 case result of
                     (SAT m,  Just stats) -> do printSat
                                                printFinalStats stats
                                                --
                                                saveGenModel clp m
                     (UNSAT,  Just stats) -> printUnsat >> printFinalStats stats
                     (TIMEOUT,Nothing)    -> printTimeout
                     _                    -> error $ "Unexpected response"
                 --
                 end <- getCPUTime
                 let elapsed_time = fromInteger (end - start) / 1000000000000.0
                 putStr "Elapsed time: "
                 print (elapsed_time :: Double)

runHyLoRes :: [BasicClause AdmLPO]
           -> Params
           -> CmdLineParams
           -> IO (Result AdmLPO, Maybe Statistics)
runHyLoRes inputClauses params clp =
    do initStats <- configureStats clp
       --
       let selFunc = fromSelFuncString (selFuncStr clp)
       runHLR params selFunc initStats $
           do result <- solve inputClauses
              --
              stats  <- getStats
              return (result, Just stats)

containsNoms :: IsOrdering cmp => BasicClause cmp -> Bool
containsNoms = not . Set.null . nomSymbols . getSignature

saveGenModel :: IsOrdering cmp => CmdLineParams -> HerbrandModel cmp -> IO ()
saveGenModel clp m = maybe (return ()) doWrite (genModel clp)
    where doWrite f = do writeFile f (show . inducedModel $ m)
                         putStrLn $ "Model saved as " ++ f