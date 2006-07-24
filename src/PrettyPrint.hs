----------------------------------------------------
--                                                --
-- PrettyPrint.hs:                                --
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

module PrettyPrint (

    -- Print Functions
    logState,

    -- Print Functions for Resolution Rules
    logConsequentForBinaryRule, logConsequentsForBinaryRule,
    logConsequentForUnaryRule,  logConsequentsForUnaryRule,

    -- Print Sat/Unsat Functions
    printUnsat, printSat, printTimeout, printFinalStatistics,

    -- Print Given
    logGivenClause,

    -- Subsumption
    logPremiseSubsumption, logSubsumptions

) where

import Control.Monad (when)

import BasicClause(BasicClause)
import FullClause(FullClause, ClauseId, clauseId)

import ClauseRepository(printClauseRepository,
                        SubsumptionInfo, SubsumptionType(..), subsumptionType,
                        fwSubsumedClause, subsumerId, subsumedClauses)


import Statistics(Statistics, printOutAllMetrics', printOutInspectionMetrics)

import RuleMetadata(RuleId)

import LR

logGivenClause :: FullClause -> HLRMonad ()
logGivenClause cl =
    do
        logRules <- mshowLogRules
        when logRules $ do
            mOut "Given: "
            mOut . show $ cl
            mOut "\n\n"

-- Subsumption logging

logPremiseSubsumption :: FullClause -> HLRMonad ()
logPremiseSubsumption cl =
    do
        shouldLogState <- mshowLogState
        when shouldLogState $ do
            mOut "Premise "
            mOut . show . clauseId $ cl
            mOut " was subsumed!\n\n"

logSubsumptions :: [SubsumptionInfo] -> HLRMonad ()
logSubsumptions sil =
    do
        shouldLogState <- mshowLogState
        when shouldLogState $ do
            mapM_ printSubsumption sil

printSubsumption :: SubsumptionInfo -> HLRMonad ()
printSubsumption si =
    case subsumptionType si of
        ForwardSubsumption   -> do
                                   mOut "Clause "
                                   mOut . show . fwSubsumedClause $ si
                                   mOut " was subsumed by the clause set!\n\n"
        BackwardSubsumption -> do
                                   mOut "New clause with id "
                                   mOut . show . subsumerId $ si
                                   mOut " subsumed old clause/s with id/s "
                                   mOut . show . subsumedClauses $ si
                                   mOut "\n\n"

-- Rule logging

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

logConsequentForBinaryRule :: RuleId -> ClauseId -> ClauseId -> BasicClause -> HLRMonad ()
logConsequentForBinaryRule ruleId mainPremiseId sidePremiseId consequent =
    do
        logRules <- mshowLogRules;
        when logRules $ do
            printBinaryRuleHeader ruleId mainPremiseId sidePremiseId
            mOut . show $ consequent
            mOut "\n\n"


logConsequentsForBinaryRule :: RuleId -> ClauseId -> ClauseId -> [BasicClause] -> HLRMonad ()
logConsequentsForBinaryRule ruleId mainPremiseId sidePremiseId consequents =
    do
        logRules <- mshowLogRules;
        when logRules $ do
            printBinaryRuleHeader ruleId mainPremiseId sidePremiseId
            printNonEmptyClauseList consequents
            mOut "\n\n"


logConsequentForUnaryRule :: RuleId -> ClauseId -> BasicClause -> HLRMonad ()
logConsequentForUnaryRule ruleId mainPremiseId consequent  =
    do
        logRules <- mshowLogRules
        when logRules $ do
            printUnaryRuleHeader ruleId mainPremiseId
            mOut . show $ consequent
            mOut "\n\n"

logConsequentsForUnaryRule :: RuleId -> ClauseId -> [BasicClause] -> HLRMonad ()
logConsequentsForUnaryRule ruleId mainPremiseId consequents  =
    do
        logRules <- mshowLogRules
        when logRules $ do
            printUnaryRuleHeader ruleId mainPremiseId
            printNonEmptyClauseList consequents
            mOut "\n\n"

printNonEmptyClauseList :: [BasicClause] -> HLRMonad ()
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

logState ::  HLRMonad ()
logState =
    do
        haveToLog <- mshowLogState
        when haveToLog $ do
            mOut "---------------\n"
            liftClauseRep printClauseRepository
            mOut "---------------\n"
        liftStats printOutInspectionMetrics