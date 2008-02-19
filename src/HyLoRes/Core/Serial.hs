module HyLoRes.Core.Serial ( runHyLoRes )

where

import Data.Foldable ( foldMap )

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.SelFunction ( fromSelFuncString )

import HyLo.Signature ( getSignature )

import HyLoRes.Config               ( Params(..))
import HyLoRes.FrontEnd.CommandLine ( CmdLineParams(..), configureStats )

import HyLoRes.Statistics       ( StatsValues )
import HyLoRes.Core.Worker.Base ( Result(..) )

import qualified HyLoRes.ClauseSet as CS

import HyLoRes.Core.Worker         ( runSerial, postProcessNew, onClauseSet_ )
import HyLoRes.Core.GivenClauseAlg ( solve )


runHyLoRes :: [BasicClause]
           -> Params
           -> CmdLineParams
           -> IO (Result, Maybe [StatsValues])
runHyLoRes input_clauses params clp =
    do stats  <- configureStats clp
       result <- runSerial go params sel_fun stats
       return (result, Just [stats])
    --
    where input_sig = foldMap getSignature input_clauses
          sel_fun   = fromSelFuncString (selFuncStr clp)
          go        = do onClauseSet_ $ CS.addAllToNew input_clauses
                         postProcessNew
                         solve input_sig

