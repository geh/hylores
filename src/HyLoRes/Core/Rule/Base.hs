{-# OPTIONS_GHC -fglasgow-exts
                -fno-warn-incomplete-patterns #-}
----------------------------------------------------
--                                                --
-- HyLoRes.Core.Rule.Base:                        --
-- The implementation of all the rules of the     --
-- calculus                                       --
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
module HyLoRes.Core.Rule.Base (

    -- Rule type
    Rule(..), Unary, Binary,

    -- Premise types
    MainPremise, MainPremiseF, SidePremise, SidePremiseF,

    -- Rule results
    BinRuleResult(..),
    UnaRuleResult(..),
    Subsumption(..), iff,

    ruleId,
    runB, runBinaryRule, mainPremises,sidePremises,
    runU, runUnaryRule,
    runParUnitRule
)

where

import HyLoRes.Core.Rule.Metadata ( RuleId(..), Subsumption(..) )

import HyLoRes.Formula    ( IsOrdering, Formula, At, Nom, killNom, flatten )
import HyLoRes.Formula.NF ( fromNF )

import HyLoRes.AdmOrdering ( IsAdmOrdering )

import HyLoRes.Clause             ( isEmpty, toFormulaList )
import HyLoRes.Clause.BasicClause ( BasicClause, add, fromList )
import HyLoRes.Clause.FullClause  ( FullClause, clauseId,
                                    splitAtDist, distFormula )

import HyLoRes.ClauseSet       ( addAllToNew )
import HyLoRes.ClauseSet.InUse ( InUseClauseSet )

import qualified HyLoRes.Statistics as Stats ( recordFiredRule )

import HyLoRes.FrontEnd.PrettyPrint ( logConsequentsForBinaryRule,
                                      logConsequentsForUnaryRule )

import HyLoRes.Core.Worker ( Worker, liftClauseSet )

type MainPremise  cmp f = FullClause cmp f
type MainPremiseF cmp f = (Formula cmp f, BasicClause cmp)

type SidePremise  cmp f = FullClause cmp f
type SidePremiseF cmp f = (Formula cmp f, BasicClause cmp)

type Consequent   cmp   = BasicClause cmp

data Unary  main
data Binary main side

iff :: Subsumption -> Bool -> Subsumption
iff s b = if b then s else None

data Rule cmp t where
    UnaryRule  :: RuleId
               -> (MainPremiseF cmp (At Nom f) -> UnaRuleResult cmp)
               -> Rule cmp (Unary (At Nom f))
    BinRule :: RuleId
               -> (MainPremiseF cmp (At Nom f)
                -> SidePremiseF cmp (At Nom g)
                -> BinRuleResult cmp)
               -> (Formula cmp (At Nom f)
                -> InUseClauseSet cmp
                -> [SidePremise cmp (At Nom g)])
               -> (Formula cmp (At Nom g)
                -> InUseClauseSet cmp
                -> [MainPremise cmp (At Nom f)])
               -> Rule cmp (Binary (At Nom f) (At Nom g))

data UnaRuleResult cmp  = UR{consequentsU           :: [Consequent cmp],
                             emptyClauseWasDerivedU :: Bool}

data BinRuleResult cmp  = BR{consequentsB           :: [Consequent cmp],
                             mainPremiseSubsumption :: Subsumption,
                             sidePremiseSubsumption :: Subsumption,
                             emptyClauseWasDerivedB :: Bool}

ruleId :: Rule cmp t -> RuleId
ruleId (UnaryRule r  _)  = r
ruleId (BinRule r _ _ _) = r


runUnaryRule :: IsOrdering cmp
             => Rule cmp (Unary a)
             -> MainPremise cmp a
             -> Worker cmp (UnaRuleResult cmp)
runUnaryRule r main =
    do let main_split  = splitAtDist main
           --
           result      = runU r main_split
           consequents = consequentsU result
           --
           rule_id     = ruleId r
       --
       liftClauseSet $ addAllToNew consequents
       --
       Stats.recordFiredRule rule_id consequents
       logConsequentsForUnaryRule rule_id (clauseId main) consequents
       --
       return result

runU :: Rule cmp (Unary a)
     -> MainPremiseF cmp a
     -> UnaRuleResult cmp
runU (UnaryRule _ f) = f


runBinaryRule :: IsOrdering cmp
              => Rule cmp (Binary a b)
              -> MainPremise cmp a
              -> SidePremise cmp b
              -> Worker cmp (BinRuleResult cmp)
runBinaryRule r main side =
    do let main_split  = splitAtDist main
           side_split  = splitAtDist side
           --
           result      = runB r main_split side_split
           consequents = consequentsB result
           --
           rule_id     = ruleId r
       --
       liftClauseSet $ addAllToNew consequents
       --
       Stats.recordFiredRule rule_id consequents
       logConsequentsForBinaryRule rule_id
                                   (clauseId main)
                                   (clauseId side)
                                   consequents
       --
       return result

runB :: Rule cmp (Binary a b)
     -> MainPremiseF cmp a
     -> SidePremiseF cmp b
     -> BinRuleResult cmp
runB (BinRule _ f _ _) = f

sidePremises :: Rule cmp (Binary a b)
             -> MainPremise cmp a
             -> InUseClauseSet cmp
             -> [SidePremise cmp b]
sidePremises (BinRule _ _ g _) = g . distFormula

mainPremises :: Rule cmp (Binary a b)
             -> SidePremise cmp b
             -> InUseClauseSet cmp
             -> [MainPremise cmp a]
mainPremises (BinRule _ _ _ g) = g . distFormula

runParUnitRule :: IsAdmOrdering cmp
               => MainPremise cmp (At Nom f)
               -> SidePremise cmp (At Nom Nom)
               -> Worker cmp (BinRuleResult cmp)
runParUnitRule = runBinaryRule $ BinRule R_ParUnit par_unit void void
    where void = undefined


{----------- Paramodulation against a unit equality clause -----------}


par_unit :: IsAdmOrdering cmp
         => MainPremiseF cmp (At Nom f)
         -> SidePremiseF cmp (At Nom Nom)
         -> BinRuleResult cmp

par_unit          (mainF, c)   (sideF, _)   = -- ({sideF,_} is singleton,
                ----------------------------  --  label(sideF) occurs {mainF,c},
 let consequent = doPar mainF `add` doPar_c   --  if {mainF,_} is singleton
     --                                             mainF > sideF
     doPar_c = fromList [doPar (fromNF f) | f <- toFormulaList c]
     --
     -- killNom will remove all traces of the nominal
     -- (even those inside toNom will be replaced)
     doPar = uncurry killNom (flatten sideF)
 in
     BR{consequentsB = [consequent],
        mainPremiseSubsumption = ByParUnit,
        sidePremiseSubsumption = None,
        emptyClauseWasDerivedB = isEmpty consequent}
