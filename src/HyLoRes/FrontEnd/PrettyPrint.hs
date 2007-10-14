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
    logPremiseSubsumption , logSubsumptions, logDuplicated

) where

import Prelude hiding ( log )

import HyLoRes.Formula ( IsOrdering, At, Nom, Opaque )

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.FullClause ( FullClause, ClauseId,
                                   clauseId, showPretty )

import HyLoRes.ClauseSet ( showClauseSet )


import HyLoRes.Statistics ( StatsValues,
                            showAllMetrics, logInspectionMetrics )

import HyLoRes.Core.Rule.Metadata ( RuleId )

import HyLoRes.Core.Worker ( Worker, liftClauseSet )
import HyLoRes.Logger ( log, LoggerEvent(..) )

import HyLoRes.Util ( separate )

logGivenClause :: IsOrdering cmp => FullClause cmp (At Nom f) -> Worker cmp ()
logGivenClause cl = log L_Rules $ concat ["Given: ", showPretty cl, "\n"]


-- Subsumption logging

logPremiseSubsumption :: FullClause cmp f -> Worker cmp ()
logPremiseSubsumption cl = log L_State $ concat ["Premise ",
                                                 show (clauseId cl),
                                                 " was subsumed!\n"]

logSubsumptions :: IsOrdering cmp => [FullClause cmp (At Nom Opaque)] -> Worker cmp ()
logSubsumptions fcls = log L_State $ concatMap showSubsumption fcls

showSubsumption :: IsOrdering cmp => FullClause cmp (At Nom Opaque) -> String
showSubsumption fcl =
            concat ["Clause ",
                    showPretty fcl,
                    " was subsumed by the clause set!\n"]

logDuplicated :: Int -> Int -> Worker cmp ()
logDuplicated n elim = log L_State $ concat ["New: ", show n, " Eliminated: ", show  elim , " duplicated clauses"] 
-- Rule logging

binaryRuleHeader :: RuleId -> ClauseId -> ClauseId -> String
binaryRuleHeader ruleId mainPId sidePId =
    concat [show ruleId, " (by ", show mainPId, " and ", show sidePId, ") :"]

unaryRuleHeader :: RuleId -> ClauseId -> String
unaryRuleHeader ruleId mainPId =
    concat [show ruleId, " (by ", show mainPId, ") :"]

showConsequents :: IsOrdering cmp => [BasicClause cmp] -> String
showConsequents [c] = show c
showConsequents cs  = concat ["{", lf_indent,
                              separate (',':lf_indent) $ map show cs,
                              lf_indent,
                              "}\n"]
    where lf_indent = "\n        "

logConsequentsForBinaryRule :: IsOrdering cmp
                            => RuleId
                            -> ClauseId
                            -> ClauseId
                            -> [BasicClause cmp]
                            -> Worker cmp ()
logConsequentsForBinaryRule ruleId mainPId sidePId cs =
    log L_Rules $ concat [binaryRuleHeader ruleId mainPId sidePId,
                          showConsequents cs]


logConsequentsForUnaryRule :: IsOrdering cmp
                           => RuleId
                           -> ClauseId
                           -> [BasicClause cmp]
                           -> Worker cmp ()
logConsequentsForUnaryRule ruleId mainPId cs  =
    log L_Rules $ concat [unaryRuleHeader ruleId mainPId,
                          showConsequents cs]


{- Printing Sat/Unsat ---------------------------------}

printUnsat :: IO ()
printUnsat = putStrLn "The formula is unsatisfiable"

printSat :: IO ()
printSat = putStrLn "The formula is satisfiable"

printTimeout :: IO ()
printTimeout = putStrLn "Timeout reached."

printFinalStats :: [StatsValues] -> IO ()
printFinalStats =  mapM_ (\s -> showAllMetrics s >>= putStrLn)


{- Printing Functions ---------------------------------}

logState :: IsOrdering cmp => Worker cmp ()
logState = do showCS <- liftClauseSet showClauseSet
              log L_State $ unlines ["---------------",
                                     showCS,
                                     "---------------"]
              logInspectionMetrics
