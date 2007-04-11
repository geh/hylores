----------------------------------------------------
--                                                --
-- hylores.hs:                                    --
-- Main function, checks command line options     --
-- calls the parser and then runs the solver on   --
-- the input.  The file also includes the timing  --
-- routines.                                      --
--                                                --
----------------------------------------------------

{-
Copyright (C) HyLoRes 2002-2005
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

module Main (main)

where

import System(getArgs)
import System.CPUTime(getCPUTime)

import Control.Exception(Exception(DynException), throwDyn, catchDyn, block, unblock)
import Control.Concurrent(threadDelay, throwTo, myThreadId, forkIO, killThread)

import Control.Monad.State(evalStateT)
import Control.Monad.Reader(runReaderT)

import Data.Dynamic(Typeable, typeOf, TyCon, mkTyCon, mkTyConApp, toDyn)
import Data.Unique(Unique, newUnique)

import HyLoLexer(hyloLexer)
import HyLoParse(parse)

import Base(commaSeparateHdr)

import Clause(Clause(isEmpty))
import BasicClause(BasicClause, normalize)
import SelFunctions(fromSelFuncString)

import ClauseRepository(initialClauseRepositoryFor,addAllToNew,newToClauses)

import LR(HLRMonad, Params(..), initLR, liftClauseRep)

import Statistics(Statistics, MonadStatistics(getStats))

import Resolve(solve, Result(..))

import PrettyPrint(printUnsat, printSat, printTimeout, printFinalStatistics)
import CommandLine(CmdLineParams(..), showHelp, getConf, initialParams, parseParams, configureStats)

{- Timeout code -}

data TimeOut = TimeOut Unique

timeOutTc :: TyCon
timeOutTc = mkTyCon "TimeOut"

instance Typeable TimeOut where
    typeOf _ = mkTyConApp timeOutTc []


timeout :: Integer -> IO a -> IO a -> IO a
timeout secs action on_timeout =
    let {
     timeout_thread seconds parent i =
     do {
         threadDelay ((fromInteger seconds) * 1000000);
         throwTo parent (DynException (toDyn (TimeOut i)))
        }
    } in
   do {
       parent  <- myThreadId;
       i       <- newUnique;
       block (do
          timeoutThreadId <- forkIO (timeout_thread secs parent i);
          Control.Exception.catchDyn
            ( unblock (
                do {
                   result <- action;
                   killThread timeoutThreadId;
                   return result;
                   }
              )
            )
            ( \exception ->
                case exception of
                    TimeOut u | u == i -> unblock on_timeout
                    _ -> do {
                                killThread timeoutThreadId;
                                throwDyn exception
                                }
            )
         )
       }


{------------------------------------------------------}
{- Main Module ----------------------------------------}
{------------------------------------------------------}

main :: IO ()

main =
    do {
        confhyloresrc <- getConf initialParams;
        args <- getArgs;
        let clp = parseParams confhyloresrc args in
        if ( paramsOk clp )
        then do {
                 start <- getCPUTime;
                 fstr <- readFile (filename clp);
                 case (parse . hyloLexer $ fstr)
                 of {
                     (pf, kinds) ->
                     case ((any (=='m') kinds),
                           (any (=='u') kinds),
                           (any (=='h') kinds),
                           (any (=='d') kinds))
                     of {
                         (actm, actu, acth, actd) ->
                         do {
                             putStr ("\nInput:\n" ++
                                     (commaSeparateHdr " { " pf) ++
                                     " }\nEnd of input\n\n");
                             if (any isEmpty (map normalize pf))
                             then putStr ("The formula is unsatisfiable\nClauses generated: 0\n")
                             else do
                                 let params  = P{pshowLogState = logState clp,
                                                 pshowLogRules = logRules clp,
                                                 pshowSatSet = saveSat clp,
                                                 pshowOrd = complexityStr clp,
                                                 pshowTimeout = maxtimeout clp,
                                                 pactModal = actm,
                                                 pactUniv = actu,
                                                 pactHybr = acth,
                                                 pactDown = actd};
                                 result <- if (not ((maxtimeout clp) == 0))
                                               then timeout (maxtimeout clp)
                                                            (runHyLoRes pf params clp)
                                                            (return (TIMEOUT, Nothing))
                                               else (runHyLoRes pf params clp)

                                 case result of
                                    (SAT, Just stats)   -> (printSat >> printFinalStatistics stats)
                                    (UNSAT, Just stats) -> (printUnsat >> printFinalStatistics stats)
                                    (TIMEOUT, Nothing)  -> printTimeout
                                    _                   -> error ("Unexpected response: (" ++ show (fst result) ++ ", *)")

                                 end <- getCPUTime;
                                 putStr "Elapsed time: ";
                                 print ((fromInteger (end - start)) / 1000000000000 :: Double);
                         }
                        }
                    }
                }
        else showHelp;
       }

runHyLoRes :: [BasicClause] -> Params ->  CmdLineParams -> IO (Result, Maybe Statistics)
runHyLoRes pf params clp =
    do
      stats <- configureStats clp
      let initStats = (`runReaderT` stats)
      --
      let sf                 = fromSelFuncString (selFuncStr clp)
      let initClauseRepState = initialClauseRepositoryFor (pshowOrd params) sf evalStateT
      --
      let initLRState = (`evalStateT` initLR params)
      --
      initStats . initClauseRepState . initLRState $ doStuff pf


doStuff :: [BasicClause] -> HLRMonad (Result, Maybe Statistics)
doStuff pf =
    do
      liftClauseRep $ addAllToNew pf
      liftClauseRep $ newToClauses
      --
      result <- solve
      --
      stats  <- getStats
      return (result, Just stats)
