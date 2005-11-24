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
    logState,

    -- Print Functions for Resolution Rules
    logConsequentForBinaryRule, logConsequentsForBinaryRule,
    logConsequentForUnaryRule,  logConsequentsForUnaryRule,

    -- Print Sat/Unsat Functions
    printUnsat, printSat, printTimeout, printFinalStatistics,

    -- Saving the Saturated Set
--    mprintSaturatedSet,

    -- Print Given
    logGivenClause, logPremiseSubsumption

) where

import Control.Monad (when)

import SimpleClause(SimpleClause)
import qualified SimpleClause as SimpCl hiding (SimpleClause)

import ClauseRepository(TaggedClause, ClauseId, tag, printClauseRepository)

import Statistics(Statistics, printOutAllMetrics', printOutInspectionMetrics)

import RuleMetadata(RuleId)

import LR

-- import IO(hPrint, hClose, openFile, IOMode(WriteMode))

logGivenClause :: TaggedClause -> HLRMonad ()
logGivenClause cl =
    do
        logRules <- mshowLogRules
        when logRules $ do
            mOut "Given: "
            mOut . show $ cl
            mOut "\n\n"

logPremiseSubsumption :: TaggedClause -> HLRMonad()
logPremiseSubsumption cl =
    do
        logRules <- mshowLogRules
        when logRules $ do
            mOut "Premise "
            mOut . show . tag $ cl
            mOut " was subsumed!\n\n"

printBinaryRuleHeader :: RuleId -> ClauseId -> ClauseId -> HLRMonad ()
printBinaryRuleHeader ruleId mainPremiseId sidePremiseId =
    do
        mOut . show $ ruleId
        mOut " (by "
        mOut . show $ mainPremiseId
        mOut " and "
        mOut . show $ sidePremiseId
        mOut ") :"

printUnaryRuleHeader :: RuleId -> ClauseId -> HLRMonad ()
printUnaryRuleHeader ruleId mainPremiseId =
    do
        mOut .show $ ruleId
        mOut " (by "
        mOut . show $ mainPremiseId
        mOut ") :"

logConsequentForBinaryRule :: RuleId -> ClauseId -> ClauseId -> SimpleClause -> HLRMonad ()
logConsequentForBinaryRule ruleId mainPremiseId sidePremiseId consequent =
    do
        logRules <- mshowLogRules;
        when logRules $ do
            printBinaryRuleHeader ruleId mainPremiseId sidePremiseId
            mOut . show $ consequent
            mOut "\n\n"


logConsequentsForBinaryRule :: RuleId -> ClauseId -> ClauseId -> [SimpleClause] -> HLRMonad ()
logConsequentsForBinaryRule ruleId mainPremiseId sidePremiseId consequents =
    do
        logRules <- mshowLogRules;
        when logRules $ do
            printBinaryRuleHeader ruleId mainPremiseId sidePremiseId
            printNonEmptyClauseList consequents
            mOut "\n\n"


logConsequentForUnaryRule :: RuleId -> ClauseId -> SimpleClause -> HLRMonad ()
logConsequentForUnaryRule ruleId mainPremiseId consequent  =
    do
        logRules <- mshowLogRules
        when logRules $ do
            printUnaryRuleHeader ruleId mainPremiseId
            mOut . show $ consequent
            mOut "\n\n"

logConsequentsForUnaryRule :: RuleId -> ClauseId -> [SimpleClause] -> HLRMonad ()
logConsequentsForUnaryRule ruleId mainPremiseId consequents  =
    do
        logRules <- mshowLogRules
        when logRules $ do
            printUnaryRuleHeader ruleId mainPremiseId
            printNonEmptyClauseList consequents
            mOut "\n\n"

printNonEmptyClauseList :: [SimpleClause] -> HLRMonad ()
printNonEmptyClauseList clauses =
    do
        mOut "{\n        "
        mOut . show . head $ clauses
        mapM_ (\c -> mOut ",\n        " >> mOut (show c)) (tail clauses)
        mOut "\n        }"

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

logState ::  HLRMonad ()
logState =
    do
        logState <- mshowLogState
        when logState $ do
            mOut "---------------\n"
            liftClauseRep printClauseRepository
            mOut "---------------\n"
        liftStats printOutInspectionMetrics