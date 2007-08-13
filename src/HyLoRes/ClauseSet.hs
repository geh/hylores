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

    -- in-use
    getInUse,

    -- other
    asIFormula, printClauseSet
)

where

import Control.Monad(guard)
import Control.Monad.State (MonadState, MonadIO, get, gets, put, liftIO)

import Data.List(foldl', sortBy)
import Data.Maybe(catMaybes)

import Data.EnumMap ( EnumMap, (!) )
import qualified Data.EnumMap as Map ( empty, insert, delete )

import qualified Data.EnumSet as Set ( toList, null )

import HyLoRes.Util ( compareUsing, printCommaSeparateHdr, ShowRight(..) )

import HyLoRes.Formula

import HyLoRes.Clause(Clause(..))
import HyLoRes.Clause.BasicClause ( BasicClause, normalize )
import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.Clause.FullClause ( FullClause, ClauseId, makeFullClause,
                                   clauseId, opaqueClause, showPretty )

import HyLoRes.ClauseSet.Clauses(ClausesClauseSet, ComplexityParamStr)
import qualified HyLoRes.ClauseSet.Clauses as CCS(newSet, add, removeById,
                                                  minView, oldView, isEmpty)

import           HyLoRes.ClauseSet.InUse      ( InUseClauseSet )
import qualified HyLoRes.ClauseSet.InUse as IU( newSet, add, remove,
                                                allClausesByFamily )

import HyLoRes.ClauseSet.Subsumption.SubsumptionTrie(SubsumptionTrie)
import qualified HyLoRes.ClauseSet.Subsumption.SubsumptionTrie as ST(empty, add, subsumes)

import HyLoRes.ClauseSet.Subsumption.ClausesByFormulaIndex(ClausesByFormulaIndex, SetOfClauseIds)
import qualified HyLoRes.ClauseSet.Subsumption.ClausesByFormulaIndex as CbFI(emptyIndex,
                                                                             addToIndex,
                                                                             addToIndexLookupSubs,
                                                                             removeFromIndex)

import HyLoRes.Formula.Rep(FormRep,IFormula)
import qualified HyLoRes.Formula.Rep as FR(emptyFR, insertInRep, getIndex)


type New     cmp = [BasicClause cmp]
type Clauses cmp = ClausesClauseSet cmp
type InUse   cmp = InUseClauseSet cmp

type ClauseSet   cmp a = forall m. (MonadState (CSRecord cmp) m) => m a
type ClauseSetIO cmp a = forall m. (MonadIO m, MonadState (CSRecord cmp) m) => m a

data ClauseLocation = Clauses | InUse

data CSRecord cmp  = CR{new              :: New cmp,
                        clauses          :: Clauses cmp,
                        inUse            :: InUse cmp,
                        allFullClauses   :: EnumMap ClauseId (ClauseLocation, FullClause cmp (At Nom Opaque)),
                        formRep          :: FormRep cmp,
                        subsTrie         :: SubsumptionTrie,
                        clausesByFormula :: ClausesByFormulaIndex,
                        nextClId         :: ClauseId,
                        selFunc          :: SelFunc cmp}

data SubsumptionType = ForwardSubsumption
                     | BackwardSubsumption
                     deriving Eq

data SubsumptionInfo cmp = FwSubs{fwSubsumedClause :: FullClause cmp (At Nom Opaque)}
                         | BwSubs{subsumerId       :: ClauseId,
                                  subsumedClauses  :: SetOfClauseIds}

subsumptionType :: SubsumptionInfo cmp -> SubsumptionType
subsumptionType (FwSubs _)   = ForwardSubsumption
subsumptionType (BwSubs _ _) = BackwardSubsumption

{- emptyClauseSet: Given

  - a complexity param string pan
  - a selection function s

  returns a new, empty, clause repository, with s as its selection function and
  p as the complexity filter of the Clauses set.
-}
emptyClauseSet :: IsOrdering cmp => ComplexityParamStr -> SelFunc cmp -> CSRecord cmp
emptyClauseSet p s = CR{new              = [],
                        clauses          = CCS.newSet p,
                        inUse            = IU.newSet,
                        allFullClauses   = Map.empty,
                        formRep          = FR.emptyFR,
                        subsTrie         = ST.empty,
                        clausesByFormula = CbFI.emptyIndex,
                        nextClId         = 0,
                        selFunc          = s}



initialClauseSetFor :: (MonadState (CSRecord cmp) m, IsOrdering cmp)
                    => ComplexityParamStr -> SelFunc cmp -> (m a -> (CSRecord cmp) -> b) -> m a -> b
initialClauseSetFor p s f = flip f $ emptyClauseSet p s


-------------------------------------------------------------------------------
-- New clauses set                                                           --
-------------------------------------------------------------------------------

{- addToNew: Given

  - a BasicClause cl
  - a ClauseSet cs

  normalizes cl and adds it to cs.New
-}
addToNew :: IsOrdering cmp => BasicClause cmp -> ClauseSet cmp ()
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
addAllToNew :: IsOrdering cmp => [BasicClause cmp] -> ClauseSet cmp ()
addAllToNew cls = sequence_ (map addToNew cls)


{- nothingInNew:
  returns True iff the New set is empty
-}
nothingInNew :: ClauseSet cmp Bool
nothingInNew  = gets (null . new)


{- nextClauseId:
  returns the next clause Id from the ClauseSet -}
nextClauseId :: ClauseSet cmp ClauseId
nextClauseId = gets nextClId


{- newContainsEmptyClause: Given

  - a ClauseSet cs

  returns True iff the New clauses set contains the empty clause
-}
newContainsEmptyClause :: IsOrdering cmp => ClauseSet cmp Bool
newContainsEmptyClause = gets (any isEmpty . new)

{- sizeOfNew: Given
  - a ClauseSet cs

  returns the number of clauses in New
-}
sizeOfNew :: ClauseSet cmp Int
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
newToClauses :: IsOrdering cmp => ClauseSet cmp [SubsumptionInfo cmp]
newToClauses =
    do
        cs <- get
        -- sort by size so potential subsumers are added first
        let sortedNew = sortBy (compareUsing size) (new cs)
        put cs{new =[]}
        subsInfo <- mapM addToClauses sortedNew
        return . catMaybes $ subsInfo

addToClauses :: IsOrdering cmp => BasicClause cmp -> ClauseSet cmp (Maybe (SubsumptionInfo cmp))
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


removeFromClauses :: FullClause cmp f -> ClauseSet cmp ()
removeFromClauses cl =
    do
        cs <- get
        put cs{clauses = CCS.removeById (clauseId cl) (clauses cs)}
        removeFromIndexes cl


{- nothingInClauses: Given

  - a ClauseSet cs

  returns True iff the Clauses set is empty
-}
nothingInClauses :: ClauseSet cmp Bool
nothingInClauses = gets (CCS.isEmpty . clauses)


{- minInClauses: Given

  - a ClauseSet cs (with a non-empty Clauses set)

  returns the minimum clause in the Clauses set (according to
  the complexity string) and removes it from Clauses
-}
minInClauses :: ClauseSet cmp (FullClause cmp (At Nom Opaque))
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
oldestInClauses :: ClauseSet cmp (FullClause cmp (At Nom Opaque))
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
addToInUse :: IsOrdering cmp => FullClause cmp (At Nom f) -> ClauseSet cmp ()
addToInUse cl =
    do
      cs      <- get
      put cs{inUse            = IU.add cl (inUse cs),
             allFullClauses   = Map.insert (clauseId cl) (InUse, opaqueClause cl) (allFullClauses cs),
             clausesByFormula = CbFI.addToIndex cl (clausesByFormula  cs)
             }


{- removeFromInUse: Given

  - a FullClause cl
  - a ClauseSet cs

  removes cl from the in-use set. it's assumed that cl is removed because it is
  subsumed by another clause in cs, so we don't remove it from the ordered tree list.
-}
removeFromInUse :: IsOrdering cmp => FullClause cmp (At Nom f) -> ClauseSet cmp ()
removeFromInUse cl =
    do
        cs <- get
        put cs{inUse = IU.remove cl (inUse cs)}
        removeFromIndexes cl

getInUse :: ClauseSet cmp (InUseClauseSet cmp)
getInUse = gets inUse

-------------------------------------------------------------------------------
-- Subsumption                                                               --
-------------------------------------------------------------------------------

{- subsumes: Given

  - a ClauseSet cs
  - a FullClause cl

  returns True iff cl is subsumed by a a clause in Clauses or InUse.
-}
subsumes :: FullClause cmp f -> ClauseSet cmp Bool
subsumes cl = gets (\cs -> ST.subsumes (subsTrie cs) cl)

removeClauseById :: IsOrdering cmp => ClauseId -> ClauseSet cmp ()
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
asIFormula :: IsOrdering cmp => Formula cmp (At Nom f) -> ClauseSet cmp IFormula
asIFormula f = gets $ \cs -> FR.getIndex (formRep cs) (asAtFormula f)

removeFromIndexes :: FullClause cmp f -> ClauseSet cmp ()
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

printClauseSet :: IsOrdering cmp => ClauseSetIO cmp ()
printClauseSet  =
    do
        printNew
        liftIO $ putStrLn ""
        printClauses
        liftIO $ putStrLn ""
        printInUse
        liftIO $ putStrLn ""

printNew :: IsOrdering cmp => ClauseSetIO cmp ()
printNew =
    do
        cs <- get
        liftIO $ printCommaSeparateHdr "New: { " (new cs)
        liftIO $ putStr " }"

printClauses :: IsOrdering cmp => ClauseSetIO cmp ()
printClauses = get >>= liftIO . print . clauses


printFamily :: IsOrdering cmp => String -> [FullClause cmp (At Nom f)] -> IO ()
printFamily fam cs =
    do
        putStr "    "
        print . ShowRight $ fam
        putStr ": { "
        mapM_ (\cl -> print (showPretty cl) >> putStr "\n            ") cs
        putStr "}\n"

printInUse :: IsOrdering cmp => ClauseSetIO cmp ()
printInUse =
    do
       clsByFamily <- gets $ IU.allClausesByFamily . inUse
       liftIO $ putStr "InUse: {\n"
       liftIO $ mapM_ (uncurry printFamily) clsByFamily
       liftIO $ putStr "}"
