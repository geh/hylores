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

module HyLoRes.Main ( runWithParams )

where

import System.IO          ( hSetBuffering, stdin, BufferMode(LineBuffering) )
import System.CPUTime     ( getCPUTime )

import Data.Foldable ( foldMap )

import Control.Monad       ( unless )
import Control.Applicative ( (<$>) )

import HyLo.InputFile ( parse )

import HyLoRes.Util ( commaSeparateHdr )

import HyLoRes.Clause ( Clause(isEmpty) )

import HyLoRes.Clause.BasicClause ( singletonClause )

import HyLoRes.Formula                 ( nnfAtFormula )
import HyLoRes.Formula.Transformations ( fromSimpleSig, embedUnivMod )
import HyLoRes.Formula.AdmLPO          ( AdmLPO )

import HyLo.Signature   ( getSignature )
import HyLoRes.ModelGen ( inducedModel, expand )

import HyLoRes.Config ( Params(..) )

import HyLoRes.Core.Worker ( Result(..) )
import HyLoRes.Core.SMP    ( runHyLoRes_smp )

import HyLoRes.FrontEnd.PrettyPrint ( printFinalStats )

import HyLoRes.FrontEnd.CommandLine ( CmdLineParams(..) )

import HyLoRes.Util.Timeout ( timeout )

import HyLoRes.Logger ( LoggerCfg(..) )

runWithParams :: CmdLineParams -> IO Result
runWithParams clp =
    do start <- getCPUTime
       --
       let myPutStrLn = if quietMode clp then const (return ()) else putStrLn
       --
       let fromStdIn = do myPutStrLn $ "Reading from stdin (run again with" ++
                                       "`--help' for usage options)"
                          hSetBuffering stdin LineBuffering
                          getContents
       fs  <- parse <$> maybe fromStdIn readFile (filename clp)
       --
       let sig = foldMap getSignature fs
       --
       let inputClauses = map (singletonClause . nnfAtFormula) .
                          embedUnivMod                         .
                          map (fromSimpleSig) $ fs
       --
       fs `seq` do myPutStrLn "\nInput:"
                   myPutStrLn  $ commaSeparateHdr "   " inputClauses
                   myPutStrLn "End of input\n"
       --
       if any isEmpty inputClauses
         then do myPutStrLn "The formula is unsatisfiable\nClauses generated: 0"
                 return UNSAT
         else do let params  = P{loggerCfg  = LoggerCfg{
                                                logState = mustLogState clp,
                                                logRules = mustLogRules clp,
                                                logComm  = mustLogComm  clp
                                              },
                                 clausesOrd = complexityStr clp,
                                 timeoutVal = maxtimeout clp,
                                 actModal   = True, -- TODO: FIXME
                                 actHybr    = True  -- FIXME
                                                    -- (must test for
                                                    --  input nominals or
                                                    --  state variables)
                                }
                 result <- if (maxtimeout clp) /= 0
                             then timeout (maxtimeout clp)
                                          (runHyLoRes_smp inputClauses
                                                          params
                                                          clp)
                                          (return (TIMEOUT, Nothing))
                             else (runHyLoRes_smp inputClauses params clp)
                 --
                 r <- case result of
                     (SAT m,  Just stats) ->
                               do myPutStrLn "The formula is satisfiable"
                                  unless ( quietMode clp ) $
                                    printFinalStats  stats
                                  -- HACK
                                  -- the herbrand model is expanded to the
                                  -- signature of the initial formulas, to
                                  -- account for nominals that dissappeared
                                  -- during conversion to NNF (e.g. N2:N1:P1)
                                  let m' = expand sig m
                                  saveGenModel m'
                                  return (SAT m')

                     (UNSAT,  Just stats) ->
                               do myPutStrLn "The formula is unsatisfiable"
                                  unless (quietMode clp ) $
                                    printFinalStats stats
                                  return UNSAT

                     (TIMEOUT,Nothing)    ->
                               do myPutStrLn "Timeout reached."
                                  return TIMEOUT

                     _                    ->
                               do error $ "Unexpected response"
                 --
                 end <- getCPUTime
                 let elapsed_time = fromInteger (end - start) / 1000000000000.0
                 myPutStrLn $ "Elapsed time: " ++ show (elapsed_time :: Double)
                 --
                 return r

    --
    where saveGenModel m = maybe (return ()) doWrite (genModel clp)
              where doWrite f = do writeFile f (show $ inducedModel m)
                                   unless ( quietMode clp ) $
                                          putStrLn $ "Model saved as " ++ f


runHyLoRes :: [BasicClause AdmLPO]
           -> Params
           -> CmdLineParams
           -> IO (Result AdmLPO, Maybe StatsValues)
runHyLoRes inputClauses params clp =
    do statsValues <- configureStats clp
       --
       let selFunc = fromSelFuncString (selFuncStr clp)
       runHLR params selFunc statsValues $
           do result <- solve inputClauses selFunc
              --
              return (result, Just statsValues)

