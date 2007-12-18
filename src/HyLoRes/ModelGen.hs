module HyLoRes.ModelGen ( HerbrandModel, buildHerbrandModel,
                          inducedModel, expand )

where

import Control.Applicative ( (<$>) )

import Control.Monad.State ( State, get, put, evalState, execState,
                             foldM, when )

import Data.List ( sortBy )

import Data.Set ( Set )
import qualified Data.Set as Set

import Data.Map ( Map, (!) )
import qualified Data.Map as Map

import Data.Foldable ( foldMap )
import Data.Maybe    ( fromJust )

import HyLo.Model          ( (|/=) )
import HyLo.Model.Herbrand ( inducedModel, expand, removeWorld )
import qualified HyLo.Model          as M
import qualified HyLo.Model.Herbrand as H

import HyLoRes.ClauseSet.InUse ( InUseClauseSet, allClausesOpaquedIdx,
                                 unitEqIdx, nonUnitEqIdx,
                                 atPropIdx, atDiaNomIdx )

import HyLo.Signature ( getSignature, buildSignature, nomSymbols )
import qualified HyLo.Signature.Simple as S

import HyLoRes.Clause             ( toFormulaList, toAscFormulaList )
import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.FullClause  ( FullClause, distFormula, splitAtDist,
                                    doCase, AtFormulaCases(..) , defaultIs )

import HyLoRes.Formula ( IsOrdering, At, Nom, Prop, Diam, Opaque,
                         NomSymbol, RelSymbol(..), PropSymbol, VarSymbol, NomId,
                         unHLR, isInputNom, inputNom, nomId, at, nom,
                         symbol, label, relSym, subf, flatten, spyU )
import HyLoRes.Formula.NF ( fromNF )
import qualified HyLo.Formula.NNF as NNF

import HyLoRes.Formula.Transformations ( fromHyLoResNom, fromHyLoResProp,
                                         fromHyLoResRel, fromHyLoResVar )


type HerbrandModel = H.HerbrandModel S.NomSymbol S.PropSymbol S.RelSymbol

buildHerbrandModel :: IsOrdering cmp
                   => [BasicClause cmp]
                   -> InUseClauseSet cmp
                   -> HerbrandModel
buildHerbrandModel inputCls iu = evalState go (nextNomId, Map.empty)
  where nextNomId    = 1 + maxNomId all_noms
        all_noms     = Set.toList . nomSymbols $ foldMap getSignature inputCls
        --
        (_,es,ps,rs) = execState (mapM_ eps cls) (m_ids,ids,Set.empty,Set.empty)
        cls          = sortBy liftedOrdering $
                              concat [allClausesOpaquedIdx (unitEqIdx    iu),
                                      allClausesOpaquedIdx (nonUnitEqIdx iu),
                                      allClausesOpaquedIdx (atPropIdx    iu),
                                      allClausesOpaquedIdx (atDiaNomIdx  iu)]
        ids          = Set.fromList [unHLR $ at i (nom i) | i <- all_noms]
        m_ids        = Map.fromList [(i,i) | i <- all_noms]
        --
        (rsU,rsNU)  = Set.partition hasUnivMod rs
        mkNomsU     = concatMap (\(i,_,j) -> [i,j]) . map flatten . Set.toList
        --
        hasUnivMod   = (Univ ==) . relSym . subf
        simpler_sig  = fmap toSimpleSig . useInputNoms
        f s          = Set.fromList <$> mapM simpler_sig (Set.toList s)
        go           = do es'   <- f es
                          ps'   <- f ps
                          rs'   <- f rsNU
                          --
                          let i_n = (H.herbrand es' ps' rs')
                          --
                          spyU' <- fromHyLoResNom <$> mapNomInserting spyU
                          nomsU <- Set.delete spyU'    .
                                   Set.fromList        .
                                   map fromHyLoResNom <$>
                                   (mapM mapNomInserting $ mkNomsU rsU)
                          let s' = buildSignature nomsU Set.empty Set.empty
                          --
                          return $ expand s' (removeWorld spyU' i_n)


eps :: IsOrdering cmp
    => FullClause cmp (At Nom Opaque)
    -> State (Map (NomSymbol cmp) (NomSymbol cmp),
              Set (NNF_FormHLR cmp (At Nom Nom)),
              Set (NNF_FormHLR cmp (At Nom Prop)),
              Set (NNF_FormHLR cmp (At Nom (Diam Nom)))) ()
eps c =
    do (m_es, es,ps,rs) <- get
       --
       let i_c    = inducedModel $ H.herbrand es ps rs
       --
       let weak_reduced f = let i = symbol . label $ f
                            in  i == M.valN i_c i
           tr_false f     = NNF.doCase f (NNF.defaultIs (\_ -> (i_c, g) |/= f)){
                   NNF.atNom     = \f' -> or [ (i_c, g) |/= f',
                                               let (i,j) = flatten f'
                                               in  m_es ! i > j],
                   NNF.atDiamNom = \f' -> (i_c, g) |/= f'
                      -- in this context, i think it suffices
                      -- to test for false, and by
                      -- construction it will imply tr-false
                 }
       --
       when ( weak_reduced (distFormula c) && all tr_false (rest c) ) $
         doCase c (defaultIs err){
           atNom     = \cl -> put (uncurry Map.insert (flatten $ distF cl) m_es,
                                   Set.insert (distF cl) es,
                                   ps,
                                   rs),
           atProp    = \cl -> when ( (i_c, g) |/= distF cl ) $
                                put (m_es, es,  Set.insert (distF cl) ps, rs),
           atDiamNom = \cl -> when ( (i_c, g) |/= distF cl ) $
                                put (m_es, es, ps, Set.insert (distF cl) rs)
              }
    where g       = anyValFor c
          err     = error "buildHerbrandModel: unexpected distFormula type"
          distF   = unHLR . distFormula
          rest    = map (unHLR . fromNF) . toFormulaList . snd . splitAtDist


-- this is only to provide a type witness to guide ghc 6.6.1's type checker
-- (which seems to be quite lost without it)
anyValFor :: FullClause cmp f ->  M.Valuation (VarSymbol cmp) (NomSymbol cmp)
anyValFor _ = M.newVal (error "buildHerbrandModel: anyValFor")


-- this is the admissible formula ordering lifted to the clause level
-- (it wasn't implemented in BasicClause because Data.Set idiotically does
-- not provide toDescList....)
liftedOrdering :: IsOrdering cmp
               => FullClause cmp f
               -> FullClause cmp f
               -> Ordering
liftedOrdering c d = compare (reverse $ toAscFormulaList c)
                             (reverse $ toAscFormulaList d)

maxNomId :: IsOrdering cmp => [NomSymbol cmp] -> NomId
maxNomId ns = fromJust . maximum $ Just 0 : [nomId i | i <- ns]

type NomCleaner cmp  = State (NomId, Map (NomSymbol cmp) (NomSymbol cmp))
type NNF_Form f = NNF.Formula S.NomSymbol S.PropSymbol S.RelSymbol S.StateVar f
type NNF_FormHLR cmp f = NNF.Formula (NomSymbol  cmp)
                                     (PropSymbol cmp)
                                     (RelSymbol  cmp)
                                     (VarSymbol  cmp)
                                     f

useInputNoms :: IsOrdering cmp
             => NNF_FormHLR cmp f
             -> NomCleaner cmp (NNF_FormHLR cmp f)
useInputNoms f = foldM useInputNomFor f noms
    where noms = Set.toList . nomSymbols . getSignature $ f

useInputNomFor :: IsOrdering cmp
               => NNF_FormHLR cmp f
               -> NomSymbol cmp
               -> NomCleaner cmp (NNF_FormHLR cmp f)
useInputNomFor f i
    | isInputNom i = return f
    | otherwise    = do j <- mapNomInserting i
                        return $ NNF.replaceNom i j f

mapNomInserting :: IsOrdering cmp
                => NomSymbol cmp
                -> NomCleaner cmp (NomSymbol cmp)
mapNomInserting i
    | isInputNom i = return i
    | otherwise    = do (next, m) <- get
                        case Map.lookup i m of
                          Nothing -> do let j = inputNom next
                                        put (next+1, Map.insert i j m)
                                        return j
                          Just j  -> return j

toSimpleSig :: NNF_FormHLR cmp f -> NNF_Form f
toSimpleSig = NNF.mapSig fromHyLoResNom
                         fromHyLoResProp
                         fromHyLoResRel
                         fromHyLoResVar
