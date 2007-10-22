module HyLoRes.ModelGen ( HerbrandModel, buildHerbrandModel, inducedModel )

where

import Control.Applicative ( (<$>) )

import Control.Monad.State ( State, get, put, evalState, foldM, ap )

import qualified Data.Set as Set

import Data.Map ( Map )
import qualified Data.Map as Map

import Data.Foldable ( foldMap )
import Data.Maybe    ( fromJust )

import HyLo.Model.Herbrand ( inducedModel )
import qualified HyLo.Model.Herbrand as H

import HyLoRes.ClauseSet.InUse ( InUseClauseSet, keys, allClausesIdx,
                                 atNomIdx, atPropIdx, atDiaNomIdx )

import HyLo.Signature ( getSignature, nomSymbols )

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.FullClause  ( distFormula )

import HyLoRes.Formula ( IsOrdering, Formula,
                         NomSymbol, RelSymbol, PropSymbol, NomId,
                         at, nom, prop, unHLR,
                         replaceNom, isSkolemNom, inputNom, nomId )

type HerbrandModel cmp = H.HerbrandModel (NomSymbol  cmp)
                                         (PropSymbol cmp)
                                         (RelSymbol  cmp)

buildHerbrandModel :: IsOrdering cmp
                   => [BasicClause cmp]
                   -> InUseClauseSet cmp
                   -> HerbrandModel cmp
buildHerbrandModel inputClauses iu = evalState go (nextNomId, Map.empty)
    where nextNomId = 1 + maxNomId all_noms
          all_noms = Set.toList . nomSymbols $ foldMap getSignature inputClauses
          --
          es = [at i (nom j)  | (i,j) <- keys (atNomIdx  iu)] ++
               [at i (nom i)  |    i  <- all_noms]
          ps = [at i (prop p) | (i,p) <- keys (atPropIdx iu)]
          rs = [distFormula c |     c <- allClausesIdx (atDiaNomIdx iu)]
          --
          go = do let f l = Set.fromList . map unHLR <$> mapM useInputNoms l
                  return H.herbrand `ap` (f es) `ap` (f ps) `ap` (f rs)


maxNomId :: IsOrdering cmp => [NomSymbol cmp] -> NomId
maxNomId ns = fromJust . maximum $ Just 0 : [nomId i | i <- ns]

type NomCleaner cmp = State (NomId, Map (NomSymbol cmp) (NomSymbol cmp))

useInputNoms :: IsOrdering cmp
             => Formula cmp f
             -> NomCleaner cmp (Formula cmp f)
useInputNoms f = foldM useInputNomFor f noms
    where noms = Set.toList . nomSymbols . getSignature $ f

useInputNomFor :: IsOrdering cmp
               => Formula cmp f
               -> NomSymbol cmp
               -> NomCleaner cmp (Formula cmp f)
useInputNomFor f i
    | not $ isSkolemNom i = return f
    | otherwise     = do (next, m) <- get
                         case Map.lookup i m of
                           Nothing -> do let j = inputNom next
                                         put (next+1, Map.insert i j m)
                                         return $ replaceNom i j f
                           --
                           Just j  -> do return $ replaceNom i j f
