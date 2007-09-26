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
    logConsequentsForBinaryRule, logConsequentsForUnaryRule,

    -- Print Sat/Unsat Functions
    printUnsat, printSat, printTimeout, printFinalStats,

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
                           SubsumptionInfo, SubsumptionType(..),
                           subsumptionType,
                           fwSubsumedClause, subsumerId, subsumedClauses)


import HyLoRes.Statistics ( StatsValues,
                            printOutAllMetrics, printOutInspectionMetrics )

import HyLoRes.Core.Rule.Metadata ( RuleId )

import HyLoRes.Core.Worker ( Worker, param, mOut, liftClauseSet )
import HyLoRes.Config ( Params (..) )

logGivenClause :: IsOrdering cmp => FullClause cmp (At Nom f) -> Worker cmp ()
logGivenClause cl =
    do
        logRules <- param mustLogRules
        when logRules $ do
            mOut "Given: "
            mOut . showPretty $ cl
            mOut "\n\n"


-- Subsumption logging

logPremiseSubsumption :: FullClause cmp f -> Worker cmp ()
logPremiseSubsumption cl =
    do
        shouldLogState <- param mustLogState
        when shouldLogState $ do
            mOut "Premise "
            mOut . show . clauseId $ cl
            mOut " was subsumed!\n\n"

logSubsumptions :: IsOrdering cmp => [SubsumptionInfo cmp] -> Worker cmp ()
logSubsumptions sil =
    do
        shouldLogState <- param mustLogState
        when shouldLogState $ do
            mapM_ printSubsumption sil

printSubsumption :: IsOrdering cmp => SubsumptionInfo cmp -> Worker cmp ()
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

printBinaryRuleHeader :: RuleId -> ClauseId -> ClauseId -> Worker cmp ()
printBinaryRuleHeader ruleId mainPremiseId sidePremiseId =
    do
        mOut . show $ ruleId
        mOut " (by "
        mOut . show $ mainPremiseId
        mOut " and "
        mOut . show $ sidePremiseId
        mOut ") :"

printUnaryRuleHeader :: RuleId -> ClauseId -> Worker cmp ()
printUnaryRuleHeader ruleId mainPremiseId =
    do
        mOut .show $ ruleId
        mOut " (by "
        mOut . show $ mainPremiseId
        mOut ") :"


logConsequentsForBinaryRule :: IsOrdering cmp
                            => RuleId
                            -> ClauseId
                            -> ClauseId
                            -> [BasicClause cmp]
                            -> Worker cmp ()
logConsequentsForBinaryRule ruleId mainPremiseId sidePremiseId consequents =
    do
        logRules <- param mustLogRules;
        when logRules $ do
            printBinaryRuleHeader ruleId mainPremiseId sidePremiseId
            case consequents of
              [consequent] -> mOut . show $ consequent
              _            -> printNonEmptyClauseList consequents
            --
            mOut "\n\n"


logConsequentsForUnaryRule :: IsOrdering cmp
                           => RuleId
                           -> ClauseId
                           -> [BasicClause cmp]
                           -> Worker cmp ()
logConsequentsForUnaryRule ruleId mainPremiseId consequents  =
    do
        logRules <- param mustLogRules
        when logRules $ do
            printUnaryRuleHeader ruleId mainPremiseId
            case consequents of
              [consequent] -> mOut . show $ consequent
              _            -> printNonEmptyClauseList consequents
            --
            mOut "\n\n"

printNonEmptyClauseList :: IsOrdering cmp
                        => [BasicClause cmp] -> Worker cmp ()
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

printFinalStats :: [StatsValues] -> IO ()
printFinalStats =  mapM_ printOutAllMetrics


{- Printing Functions ---------------------------------}

logState :: IsOrdering cmp => Worker cmp ()
logState =
    do
        haveToLog <- param mustLogState
        when haveToLog $ do
            mOut "---------------\n"
            liftClauseSet printClauseSet
            mOut "---------------\n"
        printOutInspectionMetrics
