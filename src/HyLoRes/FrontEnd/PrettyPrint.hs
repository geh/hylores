----------------------------------------------------
--                                                --
-- HyLoRes.FrontEnd.PrettyPrint:                  --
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

module HyLoRes.FrontEnd.PrettyPrint (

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

import Control.Monad ( when )

import HyLoRes.Formula ( IsOrdering, At, Nom )

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.FullClause ( FullClause, ClauseId,
                                   clauseId, showPretty )

import HyLoRes.ClauseSet ( printClauseSet,
                           SubsumptionInfo, SubsumptionType(..), subsumptionType,
                           fwSubsumedClause, subsumerId, subsumedClauses)


import HyLoRes.Statistics ( Statistics,
                            printOutAllMetrics, printOutInspectionMetrics )

import HyLoRes.Core.RuleMetadata ( RuleId )

import HyLoRes.Core.Monad

logGivenClause :: IsOrdering cmp => FullClause cmp (At Nom f) -> HLRMonad cmp ()
logGivenClause cl =
    do
        logRules <- param showLogRules
        when logRules $ do
            mOut "Given: "
            mOut . showPretty $ cl
            mOut "\n\n"


-- Subsumption logging

logPremiseSubsumption :: FullClause cmp f -> HLRMonad cmp ()
logPremiseSubsumption cl =
    do
        shouldLogState <- param showLogState
        when shouldLogState $ do
            mOut "Premise "
            mOut . show . clauseId $ cl
            mOut " was subsumed!\n\n"

logSubsumptions :: IsOrdering cmp => [SubsumptionInfo cmp] -> HLRMonad cmp ()
logSubsumptions sil =
    do
        shouldLogState <- param showLogState
        when shouldLogState $ do
            mapM_ printSubsumption sil

printSubsumption :: IsOrdering cmp => SubsumptionInfo cmp -> HLRMonad cmp ()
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

printBinaryRuleHeader :: RuleId -> ClauseId -> ClauseId -> HLRMonad cmp ()
printBinaryRuleHeader ruleId mainPremiseId sidePremiseId =
    do
        mOut . show $ ruleId
        mOut " (by "
        mOut . show $ mainPremiseId
        mOut " and "
        mOut . show $ sidePremiseId
        mOut ") :"

printUnaryRuleHeader :: RuleId -> ClauseId -> HLRMonad cmp ()
printUnaryRuleHeader ruleId mainPremiseId =
    do
        mOut .show $ ruleId
        mOut " (by "
        mOut . show $ mainPremiseId
        mOut ") :"

logConsequentForBinaryRule :: IsOrdering cmp
                           => RuleId
                           -> ClauseId
                           -> ClauseId
                           -> BasicClause cmp
                           -> HLRMonad cmp ()
logConsequentForBinaryRule ruleId mainPremiseId sidePremiseId consequent =
    do
        logRules <- param showLogRules;
        when logRules $ do
            printBinaryRuleHeader ruleId mainPremiseId sidePremiseId
            mOut . show $ consequent
            mOut "\n\n"


logConsequentsForBinaryRule :: IsOrdering cmp
                            => RuleId
                            -> ClauseId
                            -> ClauseId
                            -> [BasicClause cmp]
                            -> HLRMonad cmp ()
logConsequentsForBinaryRule ruleId mainPremiseId sidePremiseId consequents =
    do
        logRules <- param showLogRules;
        when logRules $ do
            printBinaryRuleHeader ruleId mainPremiseId sidePremiseId
            printNonEmptyClauseList consequents
            mOut "\n\n"


logConsequentForUnaryRule :: IsOrdering cmp
                          => RuleId
                          -> ClauseId
                          -> BasicClause cmp
                          -> HLRMonad cmp ()
logConsequentForUnaryRule ruleId mainPremiseId consequent  =
    do
        logRules <- param showLogRules
        when logRules $ do
            printUnaryRuleHeader ruleId mainPremiseId
            mOut . show $ consequent
            mOut "\n\n"

logConsequentsForUnaryRule :: IsOrdering cmp
                           => RuleId
                           -> ClauseId
                           -> [BasicClause cmp]
                           -> HLRMonad cmp ()
logConsequentsForUnaryRule ruleId mainPremiseId consequents  =
    do
        logRules <- param showLogRules
        when logRules $ do
            printUnaryRuleHeader ruleId mainPremiseId
            printNonEmptyClauseList consequents
            mOut "\n\n"

printNonEmptyClauseList :: IsOrdering cmp => [BasicClause cmp] -> HLRMonad cmp ()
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
printFinalStatistics = printOutAllMetrics


{- Printing Functions ---------------------------------}

logState :: IsOrdering cmp => HLRMonad cmp ()
logState =
    do
        haveToLog <- param showLogState
        when haveToLog $ do
            mOut "---------------\n"
            liftClauseSet printClauseSet
            mOut "---------------\n"
        printOutInspectionMetrics
