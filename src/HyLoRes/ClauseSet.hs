{-# OPTIONS_GHC -fglasgow-exts #-}
----------------------------------------------------
--                                                --
-- HyLoRes.ClauseSet:                             --
-- Keeps all the clauses (New, Clauses, InUse)    --
-- used in the calculus. Answers subsumption      --
-- queries.                                       --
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

module HyLoRes.ClauseSet(
    -- types
    CSRecord, ClauseSet, ClauseId, SetOfClauseIds,

    SubsumptionType(..), SubsumptionInfo,
    subsumptionType, fwSubsumedClause, subsumerId, subsumedClauses,

    initialClauseSetFor,

    -- manipulators
    addToNew, addAllToNew, newToClauses, minInClauses, oldestInClauses,
    addToInUse, removeFromInUse,

    -- observers
    nextClauseId, sizeOfNew, nothingInNew, newContainsEmptyClause, nothingInClauses,
     candidatesTo,

    -- other
    asIFormula, printClauseSet

) where

import Control.Monad(guard)
import Control.Monad.State (MonadState, MonadIO, get, gets, put, liftIO)

import Data.List(foldl', sortBy)
import Data.Maybe(catMaybes)

import Data.IntMap(IntMap, (!))
import qualified Data.IntMap as Map(empty, insert, delete)

import qualified Data.IntSet as Set(toList, null)

{- Imported Own Types -}
import HyLoRes.Util(compareUsing, printCommaSeparateHdr)

import HyLoRes.Formula

import HyLoRes.Clause(Clause(..))
import HyLoRes.Clause.BasicClause(BasicClause, normalize)
import HyLoRes.Clause.FullClause(FullClause, SelFunc, ClauseId, makeFullClause, clauseId, distFormula)

import HyLoRes.ClauseSet.Clauses(ClausesClauseSet, ComplexityParamStr)
import qualified HyLoRes.ClauseSet.Clauses as CCS(newSet, add, removeById,
                                                  minView, oldView, isEmpty)

import           HyLoRes.ClauseSet.InUse      ( InUseClauseSet )
import qualified HyLoRes.ClauseSet.InUse as IU( newSet, add, remove,
                                                allClausesIndexByNom, clauses, clausesByFamily,
                                                atNomPropIndex, atNomNegPropIndex,
                                                eqNomIndex,     notEqNomIndex,
                                                atNomBoxIndex,  atNomBoxInvIndex,
                                                relNomIndex,    relTargetNomIndex,
                                                relInvNomIndex, relInvTargetNomIndex)

import HyLoRes.ClauseSet.Subsumption.SubsumptionTrie(SubsumptionTrie)
import qualified HyLoRes.ClauseSet.Subsumption.SubsumptionTrie as ST(empty, add, subsumes)

import HyLoRes.ClauseSet.Subsumption.ClausesByFormulaIndex(ClausesByFormulaIndex, SetOfClauseIds)
import qualified HyLoRes.ClauseSet.Subsumption.ClausesByFormulaIndex as CbFI(emptyIndex,
                                                                             addToIndex,
                                                                             addToIndexLookupSubs,
                                                                             removeFromIndex)

import HyLoRes.Formula.Rep(FormRep,IFormula)
import qualified HyLoRes.Formula.Rep as FR(emptyFR, insertInRep, getIndex)

import HyLoRes.Core.RuleMetadata(RuleId(..), PremiseType(..))

type New     = [BasicClause]
type Clauses = ClausesClauseSet
type InUse   = InUseClauseSet

type ClauseSet a   = forall m. (MonadState CSRecord m) => m a
type ClauseSetIO a   = forall m. (MonadIO m, MonadState CSRecord m) => m a

data ClauseLocation = Clauses | InUse

data CSRecord = CR{new              :: New,
                   clauses          :: Clauses,
                   inUse            :: InUse,
                   allFullClauses   :: IntMap (ClauseLocation, FullClause), -- ClauseId is the key
                   formRep          :: FormRep,
                   subsTrie         :: SubsumptionTrie,
                   clausesByFormula :: ClausesByFormulaIndex,
                   nextClId         :: Int,
                   selFunc          :: SelFunc}

data SubsumptionType = ForwardSubsumption
                     | BackwardSubsumption
                     deriving Eq

data SubsumptionInfo = FwSubs{fwSubsumedClause :: FullClause }
                     | BwSubs{subsumerId       :: ClauseId,
                              subsumedClauses  :: SetOfClauseIds}

subsumptionType :: SubsumptionInfo -> SubsumptionType
subsumptionType (FwSubs _)   = ForwardSubsumption
subsumptionType (BwSubs _ _) = BackwardSubsumption

{- emptyClauseSet: Given

  - a complexity param string pan
  - a selection function s

  returns a new, empty, clause repository, with s as its selection function and
  p as the complexity filter of the Clauses set.
-}
emptyClauseSet :: ComplexityParamStr -> SelFunc -> CSRecord
emptyClauseSet p s = CR{new              = [],
                    clauses          = CCS.newSet p,
                    inUse            = IU.newSet,
                    allFullClauses   = Map.empty,
                    formRep          = FR.emptyFR,
                    subsTrie         = ST.empty,
                    clausesByFormula = CbFI.emptyIndex,
                    nextClId         = 0,
                    selFunc          = s}



initialClauseSetFor :: (MonadState CSRecord m) => ComplexityParamStr -> SelFunc -> (m a -> CSRecord -> b) -> m a -> b
initialClauseSetFor p s f = flip f $ emptyClauseSet p s


-------------------------------------------------------------------------------
-- New clauses set                                                           --
-------------------------------------------------------------------------------

{- addToNew: Given

  - a BasicClause cl
  - a ClauseSet cs

  normalizes cl and adds it to cs.New
-}

addToNew :: BasicClause -> ClauseSet ()
addToNew cl = do
                cs <- get
                let oldNew = new cs
                let cl' = normalize cl
                fr' <- return $! foldl' FR.insertInRep (formRep cs)  (toAscFormulaList cl')
                put cs{new = cl':oldNew, formRep = fr'}


{- addAllToNew: Given

  - a list of BasicClauses
  - a ClauseSet cs

  adds all the given clauses to New (using addToNew)
-}
addAllToNew :: [BasicClause] -> ClauseSet ()
addAllToNew cls = sequence_ (map addToNew cls)


{- nothingInNew:
  returns True iff the New set is empty
-}
nothingInNew :: ClauseSet Bool
nothingInNew  = gets (null . new)

{- nextClauseId:
  returns the next clause Id from the ClauseSet -}

nextClauseId :: ClauseSet ClauseId
nextClauseId = gets nextClId

{- newContainsEmptyClause: Given

  - a ClauseSet cs

  returns True iff the New clauses set contains the empty clause
-}
newContainsEmptyClause :: ClauseSet Bool
newContainsEmptyClause = gets (any isEmpty . new)

{- sizeOfNew: Given
  - a ClauseSet cs

  returns the number of clauses in New
-}
sizeOfNew :: ClauseSet Int
sizeOfNew = gets $ length . new

-------------------------------------------------------------------------------
-- Clauses set                                                               --
-------------------------------------------------------------------------------

{- newToClauses: Given

  - a ClauseSet cs

  all clauses in New not subsumed by cs are moved to Clauses;
  subsumed clauses are discarded; clauses (either in Clauses or InUse)
  subsumed by any of the new clauses are also removed. A list with
  information on subsumptions is returned
-}
newToClauses :: ClauseSet [SubsumptionInfo]
newToClauses =
    do
        cs <- get
        -- sort by size so potential subsumers are added first
        let sortedNew = sortBy (compareUsing size) (new cs)
        put cs{new =[]}
        subsInfo <- mapM addToClauses sortedNew
        return . catMaybes $ subsInfo

addToClauses :: BasicClause -> ClauseSet (Maybe SubsumptionInfo)
addToClauses cl =
    do
        newClauseId    <- gets nextClId
        cs             <- get
        fullCl         <- return $! makeFullClause (formRep cs) (selFunc cs) newClauseId cl
        -- is the new clause redundant?
        wasSubsumed    <- subsumes fullCl
        if wasSubsumed
          then return . Just $ FwSubs fullCl
          else do
            (bwSubs, cbF') <- return $! CbFI.addToIndexLookupSubs fullCl (clausesByFormula  cs)
            put cs{clauses          = CCS.add fullCl (clauses cs),
                   allFullClauses   = Map.insert newClauseId (Clauses, fullCl) (allFullClauses cs),
                   subsTrie         = ST.add fullCl (subsTrie cs),
                   clausesByFormula = cbF',
                   nextClId         = newClauseId + 1}
            mapM_ removeClauseById . Set.toList $ bwSubs
            return $ do guard ( not $ Set.null bwSubs )
                        return $ BwSubs newClauseId bwSubs


removeFromClauses :: FullClause -> ClauseSet ()
removeFromClauses cl =
    do
        cs <- get
        put cs{clauses = CCS.removeById (clauseId cl) (clauses cs)}
        removeFromIndexes cl


{- nothingInClauses: Given

  - a ClauseSet cs

  returns True iff the Clauses set is empty
-}
nothingInClauses :: ClauseSet Bool
nothingInClauses = gets (CCS.isEmpty . clauses)


{- minInClauses: Given

  - a ClauseSet cs (with a non-empty Clauses set)

  returns the minimum clause in the Clauses set (according to
  the complexity string) and removes it from Clauses
-}
minInClauses :: ClauseSet FullClause
minInClauses =
    do
        cs            <- get
        Just (cl, c') <- return $! CCS.minView (clauses cs)
        put cs{clauses = c'}
        removeFromIndexes cl
        return cl


{- oldestInClauses: Given

  - a ClauseSet cs (with a non-empty Clauses set)

  returns the oldest clause in the Clauses set and removes it from Clauses
-}
oldestInClauses :: ClauseSet FullClause
oldestInClauses =
    do
        cs <- get
        Just (cl, c') <- return $! CCS.oldView (clauses cs)
        put cs{clauses = c'}
        removeFromIndexes cl
        return cl

-------------------------------------------------------------------------------
-- InUse clauses set                                                         --
-------------------------------------------------------------------------------

{- addToInUse: Given

  - a FullClause cl
  - a ClauseSet cs

  adds cl to InUse. As a precondition, cl
  must have been formerly part of the clause set (since it won't be
  added to the ordered tree list)
-}
addToInUse :: FullClause -> ClauseSet ()
addToInUse cl =
    do
        cs      <- get
        put cs{inUse            = addToIndex cl (inUse cs),
               allFullClauses   = Map.insert (clauseId cl) (InUse, cl) (allFullClauses cs),
               clausesByFormula = CbFI.addToIndex cl (clausesByFormula  cs)
               }


addToIndex :: FullClause -> InUseClauseSet -> InUseClauseSet
addToIndex cl cs =  case (family $ distFormula cl) of
                        AtnP       -> cs {IU.atNomPropIndex       = IU.add cl (IU.atNomPropIndex       cs) }
                        AtnNotP    -> cs {IU.atNomNegPropIndex    = IU.add cl (IU.atNomNegPropIndex    cs) }
                        Eqnm       -> cs {IU.eqNomIndex           = IU.add cl (IU.eqNomIndex           cs) }
                        Neqnm      -> cs {IU.notEqNomIndex        = IU.add cl (IU.notEqNomIndex        cs) }
                        AtnBoxF    -> cs {IU.atNomBoxIndex        = IU.add cl (IU.atNomBoxIndex        cs) }
                        AtnBoxInvF -> cs {IU.atNomBoxInvIndex     = IU.add cl (IU.atNomBoxInvIndex     cs) }
                        Relnm      -> cs {IU.relNomIndex          = IU.add cl (IU.relNomIndex          cs),
                                          IU.relTargetNomIndex    = IU.add cl (IU.relTargetNomIndex    cs) }
                        RelInvnm   -> cs {IU.relInvNomIndex       = IU.add cl (IU.relInvNomIndex       cs),
                                          IU.relInvTargetNomIndex = IU.add cl (IU.relInvTargetNomIndex cs) }
                        _          -> error $ "Unexpected request 'addToIndex " ++ (show cl)


{- removeFromInUse: Given

  - a FullClause cl
  - a ClauseSet cs

  removes cl from the in-use set. it's assumed that cl is removed because it is
  subsumed by another clause in cs, so we don't remove it from the ordered tree list.
-}
removeFromInUse :: FullClause -> ClauseSet ()
removeFromInUse cl =
    do
        cs <- get
        put cs{inUse = removeFromIndex cl (inUse cs)}
        removeFromIndexes cl

removeFromIndex :: FullClause -> InUseClauseSet -> InUseClauseSet
removeFromIndex cl cs =  case (family $ distFormula cl) of
                           AtnP       -> cs {IU.atNomPropIndex       = IU.remove cl (IU.atNomPropIndex       cs) }
                           AtnNotP    -> cs {IU.atNomNegPropIndex    = IU.remove cl (IU.atNomNegPropIndex    cs) }
                           Eqnm       -> cs {IU.eqNomIndex           = IU.remove cl (IU.eqNomIndex           cs) }
                           Neqnm      -> cs {IU.notEqNomIndex        = IU.remove cl (IU.notEqNomIndex        cs) }
                           AtnBoxF    -> cs {IU.atNomBoxIndex        = IU.remove cl (IU.atNomBoxIndex        cs) }
                           AtnBoxInvF -> cs {IU.atNomBoxInvIndex     = IU.remove cl (IU.atNomBoxInvIndex     cs) }
                           Relnm      -> cs {IU.relNomIndex          = IU.remove cl (IU.relNomIndex          cs),
                                             IU.relTargetNomIndex    = IU.remove cl (IU.relTargetNomIndex    cs) }
                           RelInvnm   -> cs {IU.relInvNomIndex       = IU.remove cl (IU.relInvNomIndex       cs),
                                             IU.relInvTargetNomIndex = IU.remove cl (IU.relInvTargetNomIndex cs) }
                           _          -> error $ "Unexpected request 'removeFromIndex " ++ (show cl)


candidatesTo :: PremiseType -> RuleId -> Formula -> ClauseSet [FullClause]
candidatesTo pt rule f = gets $ candidatesTo' pt rule f . inUse

candidatesTo' :: PremiseType -> RuleId -> Formula -> InUseClauseSet -> [FullClause]
candidatesTo' Main R_ResP  given =          IU.clauses (prefix    given) (propSym   given) . IU.atNomNegPropIndex
candidatesTo' Side R_ResP  given =          IU.clauses (prefix    given) (propSym   given) . IU.atNomPropIndex
candidatesTo' Main R_ResN  given =          IU.clauses (prefix    given) (targetNom given) . IU.notEqNomIndex
candidatesTo' Side R_ResN  given =          IU.clauses (prefix    given) (targetNom given) . IU.eqNomIndex
candidatesTo' Main R_Box   given = allFrom [IU.clauses (prefix    given) (relSym    given) . IU.atNomBoxIndex,
                                            IU.clauses (prefix    given) (relSym    given) . IU.atNomBoxInvIndex]
candidatesTo' Side R_Box   given = allFrom [IU.clauses (prefix    given) (relSym    given) . IU.relNomIndex,
                                            IU.clauses (prefix    given) (relSym    given) . IU.relInvNomIndex]
candidatesTo' Main R_BoxI  given = allFrom [IU.clauses (targetNom given) (relSym    given) . IU.atNomBoxIndex,
                                            IU.clauses (targetNom given) (relSym    given) . IU.atNomBoxInvIndex]
candidatesTo' Side R_BoxI  given = allFrom [IU.allClausesIndexByNom      (prefix    given) . IU.relTargetNomIndex,
                                            IU.allClausesIndexByNom      (prefix    given) . IU.relInvTargetNomIndex]
candidatesTo' Main R_ResB  given =          IU.clauses (prefix    given) (relSym    given) . IU.atNomBoxIndex
candidatesTo' Side R_ResB  _     = error "Side premises for R_ResB are not stored!"
candidatesTo' Main R_ResBI given =          IU.clauses (prefix    given) (relSym    given) . IU.atNomBoxInvIndex
candidatesTo' Side R_ResBI _     = error "Side premises for R_ResBI are not stored!"
candidatesTo' Main R_ParP  given = allFrom [IU.allClausesIndexByNom      (prefix    given) . IU.atNomPropIndex,
                                            IU.allClausesIndexByNom      (prefix    given) . IU.atNomNegPropIndex]
candidatesTo' Side R_ParP  given =          IU.allClausesIndexByNom      (prefix    given) . IU.eqNomIndex
candidatesTo' Main R_ParN  given = allFrom [IU.allClausesIndexByNom      (prefix    given) . IU.eqNomIndex,
                                            IU.allClausesIndexByNom      (prefix    given) . IU.notEqNomIndex]
candidatesTo' Side R_ParN  given =          IU.allClausesIndexByNom      (prefix    given) . IU.eqNomIndex
candidatesTo' Main R_ParB  given = allFrom [IU.allClausesIndexByNom      (prefix    given) . IU.atNomBoxIndex,
                                            IU.allClausesIndexByNom      (prefix    given) . IU.atNomBoxInvIndex]
candidatesTo' Side R_ParB  given =          IU.allClausesIndexByNom      (prefix    given) . IU.eqNomIndex
candidatesTo' Main R_ParR  given =          IU.allClausesIndexByNom      (prefix    given) . IU.relNomIndex
candidatesTo' Side R_ParR  given =          IU.allClausesIndexByNom      (prefix    given) . IU.eqNomIndex
candidatesTo' pt   rule    _     = error $ "Unexpected request 'candidatesTo " ++ (show pt) ++ " " ++ (show rule) ++ "'!"

propSym :: Formula -> Prop
propSym = proposition . removePrefix

relSym :: Formula -> Rel
relSym = relation . removePrefix

allFrom :: [InUseClauseSet -> [FullClause]] -> InUseClauseSet -> [FullClause]
allFrom fs = \iu -> concatMap ($ iu) fs

-------------------------------------------------------------------------------
-- Subsumption                                                               --
-------------------------------------------------------------------------------

{- subsumes: Given

  - a ClauseSet cs
  - a FullClause cl

  returns True iff cl is subsumed by a a clause in Clauses or InUse.
-}
subsumes :: FullClause -> ClauseSet Bool
subsumes cl = gets (\cs -> ST.subsumes (subsTrie cs) cl)

removeClauseById :: ClauseId -> ClauseSet ()
removeClauseById clId =
    do
        (location, fullClause) <- gets $ (! clId) . allFullClauses
        case location of
            Clauses -> removeFromClauses fullClause
            InUse   -> removeFromInUse fullClause


-------------------------------------------------------------------------------
-- Other                                                                     --
-------------------------------------------------------------------------------
{- asIFormula: Given

  - a ClauseSet cs
  - a Formula f

  returns the IFormula associated to f (f must already be in cs)
-}
asIFormula :: Formula-> ClauseSet IFormula
asIFormula f = gets (\cs -> FR.getIndex (formRep cs) f)

removeFromIndexes :: FullClause -> ClauseSet ()
removeFromIndexes cl =
    do
        cs <- get
        let clId = clauseId cl
        let atc' = Map.delete clId (allFullClauses cs)
        let cbf' = CbFI.removeFromIndex cl (clausesByFormula cs)
        put cs{allFullClauses   = atc',
               clausesByFormula = cbf'}


-------------------------------------------------------------------------------
-- Show                                                                      --
-------------------------------------------------------------------------------

printClauseSet :: ClauseSetIO ()
printClauseSet  =
    do
        printNew
        liftIO $ putStr "\n"
        printClauses
        liftIO $ putStr "\n"
        printInUse
        liftIO $ putStr "\n"

printNew :: ClauseSetIO ()
printNew =
    do
        cs <- get
        liftIO $ printCommaSeparateHdr "New: { " (new cs)
        liftIO $ putStr " }"

printClauses :: ClauseSetIO ()
printClauses = get >>= liftIO . print . clauses


printFamily :: FormulaFamily -> [FullClause] -> IO ()
printFamily fam cs =
    do
        putStr "    "
        putStr . show $ fam
        putStr ": { "
        mapM_ (\cl -> print cl >> putStr "\n            ") cs
        putStr "}\n"

printInUse :: ClauseSetIO ()
printInUse =
    do
       clsByFamily <- gets $ IU.clausesByFamily . inUse
       liftIO $ putStr "InUse: {\n"
       liftIO $ mapM_ (uncurry printFamily) clsByFamily
       liftIO $ putStr "}"
