----------------------------------------------------
--                                                --
-- PrettyPrint.hs:                                --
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

module PrettyPrint (

    -- Print Functions
    mprintState,

    -- Print Functions for Resolution Rules
    mprintRes, mprintBox,
    mprintDis, mprintCon, mprintDia,
    mprintParamAux, mprintParamRelAux, mprintParamMain, mprintParamRelMain,
    mprintArr,

    -- Print Sat/Unsat Functions
    printUnsat, printSat, printTimeout, printFinalStatistics,

    -- Saving the Saturated Set
--    mprintSaturatedSet,

    -- Print Given
    mprintGiven

) where

import Control.Monad (when)

import Base(commaSeparateHdr)
import Formula(Nominal)

import SimpleClause(SimpleClause)
import qualified SimpleClause as SimpCl hiding (SimpleClause)

import ClauseRepository(TaggedClause, ClauseId, printClauseRepository)

import Statistics(Statistics, printOutAllMetrics', printOutInspectionMetrics)

import LR

-- import IO(hPrint, hClose, openFile, IOMode(WriteMode))

mprintGiven :: TaggedClause -> HLRMonad ()
mprintGiven cl =
    do
        logRules <- mshowLogRules
        if logRules
          then do
            mOut "Given: "
            mprintTaggedClause cl
            mOut "\n\n"
          else return ()

mprintRes :: [(ClauseId,SimpleClause)] -> HLRMonad ()
mprintRes cl =
    do
        logRules <- mshowLogRules;
        if (not logRules) || null cl
            then return ()
            else do
                mOut "RES: "
                mapM_ mprintSimpleClauseWithTag cl
                mOut "\n\n"


mprintBox :: [(ClauseId,SimpleClause)] -> HLRMonad ()
mprintBox cl =
    do
        logRules <- mshowLogRules
        if (not logRules) || null cl
            then return ()
            else do
                mOut "BOX: "
                mapM_ mprintSimpleClauseWithTag cl
                mOut "\n\n"

mprintRule :: [SimpleClause] -> String -> HLRMonad ()
mprintRule cls ruleName =
    do
        logRules <- mshowLogRules;
        if (not logRules) || null cls
            then return ()
            else do
                mOut ( (commaSeparateHdr (ruleName ++ ": { ") cls) ++ " }\n\n")

mprintDis :: [SimpleClause] -> HLRMonad ()
mprintDis cl = mprintRule cl "DIS"

mprintCon :: [SimpleClause] -> HLRMonad ()
mprintCon cl = mprintRule cl "CON"

mprintDia :: [SimpleClause] -> HLRMonad ()
mprintDia cl = mprintRule cl "DIA"

mprintParamMain :: [SimpleClause] -> HLRMonad ()
mprintParamMain cl = mprintRule cl "PARM"

mprintParamRelMain :: [SimpleClause] -> HLRMonad ()
mprintParamRelMain cl = mprintRule cl "PAR-RELM"

mprintArr :: [SimpleClause] -> HLRMonad ()
mprintArr cl = mprintRule cl "ARR"

mprintParamAux :: Nominal -> Nominal -> [SimpleClause] -> HLRMonad ()
mprintParamAux oldNom newNom cls =
    do
        logRules <- mshowLogRules;
        if (not logRules) || null cls
            then return ()
            else do
                mOut ("PARX (" ++ (show oldNom) ++ " --> " ++ (show newNom) ++ "):\n" ++
                      (commaSeparateHdr "     { " cls) ++ " }\n\n")

mprintParamRelAux :: Nominal -> Nominal -> [SimpleClause] -> HLRMonad ()
mprintParamRelAux oldNom newNom cls =
    do
        logRules <- mshowLogRules
        if (not logRules) || null cls
            then return ()
            else do
                mOut ("PAR-RELX (" ++ (show oldNom) ++ " --> " ++ (show newNom) ++ "):\n" ++
                      (commaSeparateHdr "         { " cls) ++ " }\n\n")


{- Printing Sat/Unsat ---------------------------------}

printUnsat :: IO ()
printUnsat = putStrLn "The formula is unsatisfiable"

printSat :: IO ()
printSat = putStrLn "The formula is satisfiable"

printTimeout :: IO ()
printTimeout = putStrLn "Timeout reached."

printFinalStatistics :: Statistics -> IO ()
printFinalStatistics = printOutAllMetrics'

{-
mprintSaturatedSet :: HLRMonad ()
mprintSaturatedSet =
    do {
        cr <- mshowClauseRep;
        mOut ("Saving the saturated set to satset.sat ...\n");
        fh <- openFile "satset.sat" WriteMode;
        hPrint fh cr;
        hClose fh;
       }
-}

{- Printing Functions ---------------------------------}

{- mprintState: Given

   - the layered resolution structure

   Shows clauses in Clauses, InUse, New. It also shows
   the current statistics if necessary
-}
mprintState ::  HLRMonad ()
mprintState = do
                  logState <- mshowLogState
                  when ( logState ) $ do
                      mOut "---------------\n"
                      liftClauseRep $ printClauseRepository
                      mOut "---------------\n"
                  liftStats $ printOutInspectionMetrics

mprintTaggedClause :: TaggedClause -> HLRMonad ()
mprintTaggedClause (n, cl) = mOut ("(" ++ show n ++ ", " ++ show cl ++ ")")

mprintSimpleClauseWithTag :: (ClauseId, SimpleClause) -> HLRMonad ()
mprintSimpleClauseWithTag (id, c) =
    do
        mOut ("(" ++ show id ++ ", ")
        mOut (show c)
        mOut ")"

