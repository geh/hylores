----------------------------------------------------
--                                                --
-- ClauseRepository.hs:                           --
-- Keeps all the clauses (New, Clauses, InUse)    --
-- used in the calculus. Answers subsumption      --
-- queries.                                       --
--                                                --
----------------------------------------------------

{-
Copyright (C) HyLoRes 2002-2005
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

module ClauseRepository (
    -- types
    CRRecord, ClauseRepository, ClauseId, SetOfClauseIds,

    SubsumptionType(..), SubsumptionInfo,
    subsumptionType, fwSubsumedClause, subsumerId, subsumedClauses,

    initialClauseRepositoryFor,

    -- manipulators
    addToNew, addAllToNew, newToClauses, minInClauses, oldestInClauses,
    addToInUse, removeFromInUse,

    -- observers
    nextClauseId, sizeOfNew, nothingInNew, newContainsEmptyClause, nothingInClauses,
    candidatesTo,

    -- other
    asIFormula, printClauseRepository

) where

import Control.Monad(guard)
import Control.Monad.State (MonadState, MonadIO, get, gets, put, liftIO)

import Data.List(foldl', sortBy)
import Data.Maybe(catMaybes)

import Data.IntMap(IntMap, (!))
import qualified Data.IntMap as Map(empty, insert, delete)

import qualified Data.IntSet as Set(toList, null)

{- Imported Own Types -}
import Base(compareUsing, printCommaSeparateHdr)

import Formula

import Clause(Clause(..))
import BasicClause(BasicClause, normalize)
import FullClause(FullClause, SelFunc, ClauseId, makeFullClause, clauseId)

import ComplClauseSet (ComplClauseSet, ComplexityParamStr)
import qualified ComplClauseSet as CCS(newSet, add, removeById,
                                       minView, oldView, isEmpty)

import InUseClauseSet(InUseClauseSet)
import qualified InUseClauseSet as IUCS(newSet, add, remove, clausesByFamily,
                                        clausesByFamilies, toList)

import SubsumptionTrie(SubsumptionTrie)
import qualified SubsumptionTrie as ST(empty, add, subsumes)

import ClausesByFormulaIndex(ClausesByFormulaIndex, SetOfClauseIds)
import qualified ClausesByFormulaIndex as CbFI(emptyIndex,
                                               addToIndex,
                                               addToIndexLookupSubs,
                                               removeFromIndex)

import Fmap (FormRep,IFormula)
import qualified Fmap as FR(emptyFR, insertInRep, getIndex)

import RuleMetadata(RuleId(..), PremiseType(..))

type New     = [BasicClause]
type Clauses = ComplClauseSet
type InUse   = InUseClauseSet

type ClauseRepository a   = forall m. (MonadState CRRecord m) => m a
type ClauseRepositoryIO a   = forall m. (MonadIO m, MonadState CRRecord m) => m a

data ClauseLocation = Clauses | InUse

data CRRecord = CR{new              :: New,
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

{- emptyRep: Given

  - a complexity param string pan
  - a selection function s

  returns a new, empty, clause repository, with s as its selection function and
  p as the complexity filter of the Clauses set.
-}
emptyRep :: ComplexityParamStr -> SelFunc -> CRRecord
emptyRep p s = CR{new              = [],
                  clauses          = CCS.newSet p,
                  inUse            = IUCS.newSet,
                  allFullClauses   = Map.empty,
                  formRep          = FR.emptyFR,
                  subsTrie         = ST.empty,
                  clausesByFormula = CbFI.emptyIndex,
                  nextClId         = 0,
                  selFunc          = s}



initialClauseRepositoryFor :: (MonadState CRRecord m) => ComplexityParamStr -> SelFunc -> (m a -> CRRecord -> b) -> m a -> b
initialClauseRepositoryFor p s f = flip f $ emptyRep p s


-------------------------------------------------------------------------------
-- New clauses set                                                           --
-------------------------------------------------------------------------------

{- addToNew: Given

  - a BasicClause cl
  - a ClauseRepository cr

  normalizes cl and adds it to New
-}

addToNew :: BasicClause -> ClauseRepository ()
addToNew cl = do
                cr <- get
                let oldNew = new cr
                let cl' = normalize cl
                fr' <- return $! foldl' FR.insertInRep (formRep cr)  (toAscFormulaList cl')
                put cr{new = cl':oldNew, formRep = fr'}


{- addAllToNew: Given

  - a list of BasicClauses
  - a ClauseRepository cr

  adds all the given clauses to New (using addToNew)
-}
addAllToNew :: [BasicClause] -> ClauseRepository ()
addAllToNew cls = sequence_ (map addToNew cls)


{- nothingInNew:
  returns True iff the New set is empty
-}
nothingInNew :: ClauseRepository Bool
nothingInNew  = gets (null . new)

{- nextClauseId:
  returns the next clause Id from the ClauseRepository -}

nextClauseId :: ClauseRepository ClauseId
nextClauseId = gets nextClId

{- newContainsEmptyClause: Given

  - a ClauseRepository cr

  returns True iff the New clauses set contains the empty clause
-}
newContainsEmptyClause :: ClauseRepository Bool
newContainsEmptyClause = gets (any isEmpty . new)

{- sizeOfNew: Given
  - a ClauseRepository cr

  returns the number of clauses in New
-}
sizeOfNew :: ClauseRepository Int
sizeOfNew = gets $ length . new

-------------------------------------------------------------------------------
-- Clauses set                                                               --
-------------------------------------------------------------------------------

{- newToClauses: Given

  - a ClauseRepository cr

  all clauses in New not subsumed by cr are moved to Clauses;
  subsumed clauses are discarded; clauses (either in Clauses or InUse)
  subsumed by any of the new clauses are also removed. A list with
  information on subsumptions is returned
-}
newToClauses :: ClauseRepository [SubsumptionInfo]
newToClauses =
    do
        cr <- get
        -- sort by size so potential subsumers are added first
        let sortedNew = sortBy (compareUsing size) (new cr)
        put cr{new =[]}
        subsInfo <- mapM addToClauses sortedNew
        return . catMaybes $ subsInfo

addToClauses :: BasicClause -> ClauseRepository (Maybe SubsumptionInfo)
addToClauses cl =
    do
        newClauseId    <- gets nextClId
        cr             <- get
        fullCl         <- return $! makeFullClause (formRep cr) (selFunc cr) newClauseId cl
        -- is the new clause redundant?
        wasSubsumed    <- subsumes fullCl
        if wasSubsumed
          then return . Just $ FwSubs fullCl
          else do
            (bwSubs, cbF') <- return $! CbFI.addToIndexLookupSubs fullCl (clausesByFormula  cr)
            put cr{clauses          = CCS.add fullCl (clauses cr),
                   allFullClauses   = Map.insert newClauseId (Clauses, fullCl) (allFullClauses cr),
                   subsTrie         = ST.add fullCl (subsTrie cr),
                   clausesByFormula = cbF',
                   nextClId         = newClauseId + 1}
            mapM_ removeClauseById . Set.toList $ bwSubs
            return $ do guard ( not $ Set.null bwSubs )
                        return $ BwSubs newClauseId bwSubs


removeFromClauses :: FullClause -> ClauseRepository ()
removeFromClauses cl =
    do
        cr <- get
        put cr{clauses = CCS.removeById (clauseId cl) (clauses cr)}
        removeFromIndexes cl


{- nothingInClauses: Given

  - a ClauseRepository cr

  returns True iff the Clauses set is empty
-}
nothingInClauses :: ClauseRepository Bool
nothingInClauses = gets (CCS.isEmpty . clauses)


{- minInClauses: Given

  - a ClauseRepository cr (with a non-empty Clauses set)

  returns the minimum clause in the Clauses set (according to
  the complexity string) and removes it from Clauses
-}
minInClauses :: ClauseRepository FullClause
minInClauses =
    do
        cr            <- get
        Just (cl, c') <- return $! CCS.minView (clauses cr)
        put cr{clauses = c'}
        removeFromIndexes cl
        return cl


{- oldestInClauses: Given

  - a ClauseRepository cr (with a non-empty Clauses set)

  returns the oldest clause in the Clauses set and removes it from Clauses
-}
oldestInClauses :: ClauseRepository FullClause
oldestInClauses =
    do
        cr <- get
        Just (cl, c') <- return $! CCS.oldView (clauses cr)
        put cr{clauses = c'}
        removeFromIndexes cl
        return cl

-------------------------------------------------------------------------------
-- InUse clauses set                                                         --
-------------------------------------------------------------------------------

{- addToInUse: Given

  - a FullClause cl
  - a ClauseRepository cr

  adds cl to InUse. As a precondition, cl
  must have been formerly part of the clause repository (since it won't be
  added to the ordered tree list)
-}
addToInUse :: FullClause -> ClauseRepository ()
addToInUse cl =
    do
        cr      <- get
        put cr{inUse            = IUCS.add cl (inUse cr),
               allFullClauses   = Map.insert (clauseId cl) (InUse, cl) (allFullClauses cr),
               clausesByFormula = CbFI.addToIndex cl (clausesByFormula  cr)
               }



{- removeFromInUse: Given

  - a FullClause cl
  - a ClauseRepository cr

  removes cl from the in-use set. it's assumed that cl is removed because it is
  subsumed by another clause in cr, so we don't remove it from the ordered tree list.
-}
removeFromInUse :: FullClause -> ClauseRepository ()
removeFromInUse cl =
    do
        cr <- get
        put cr{inUse = IUCS.remove cl (inUse cr)}
        removeFromIndexes cl

candidatesTo :: PremiseType -> RuleId -> ClauseRepository [FullClause]
candidatesTo pt rule = gets $ candidatesTo' pt rule . inUse

candidatesTo' :: PremiseType -> RuleId -> InUseClauseSet -> [FullClause]
candidatesTo' Main R_ResP  = IUCS.clausesByFamily AtnNotP
candidatesTo' Side R_ResP  = IUCS.clausesByFamily AtnP
candidatesTo' Main R_ResN  = IUCS.clausesByFamily Neqnm
candidatesTo' Side R_ResN  = IUCS.clausesByFamily Eqnm
candidatesTo' Main R_Box   = IUCS.clausesByFamilies [AtnBoxF, AtnBoxInvF]
candidatesTo' Side R_Box   = IUCS.clausesByFamilies [Relnm, RelInvnm]
candidatesTo' Main R_ResB  = IUCS.clausesByFamily AtnBoxF
candidatesTo' Side R_ResB  = error "Side premises for R_ResB are not stored!"
candidatesTo' Main R_ResBI = IUCS.clausesByFamily AtnBoxInvF
candidatesTo' Side R_ResBI = error "Side premises for R_ResBI are not stored!"
candidatesTo' Main R_ParP  = IUCS.clausesByFamilies [AtnP, AtnNotP]
candidatesTo' Side R_ParP  = IUCS.clausesByFamily Eqnm
candidatesTo' Main R_ParN  = IUCS.clausesByFamilies [Eqnm, Neqnm]
candidatesTo' Side R_ParN  = IUCS.clausesByFamily Eqnm
candidatesTo' Main R_ParB  = IUCS.clausesByFamily AtnBoxF
candidatesTo' Side R_ParB  = IUCS.clausesByFamily Eqnm
candidatesTo' Main R_ParR  = IUCS.clausesByFamily Relnm
candidatesTo' Side R_ParR  = IUCS.clausesByFamily Eqnm
candidatesTo' pt   rule    = error $ "Unexpected request 'candidatesTo " ++ (show pt) ++ " " ++ (show rule) ++ "'!"

-------------------------------------------------------------------------------
-- Subsumption                                                               --
-------------------------------------------------------------------------------

{- subsumes: Given

  - a ClauseRepository cr
  - a FullClause cl

  returns True iff cl is subsumed by a a clause in Clauses or InUse.
-}
subsumes :: FullClause -> ClauseRepository Bool
subsumes cl = gets (\cr -> ST.subsumes (subsTrie cr) cl)

removeClauseById :: ClauseId -> ClauseRepository ()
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

  - a ClauseRepository cr
  - a Formula f

  returns the IFormula associated to f (f must already be in cr)
-}
asIFormula :: Formula-> ClauseRepository IFormula
asIFormula f = gets (\cr -> FR.getIndex (formRep cr) f)

removeFromIndexes :: FullClause -> ClauseRepository ()
removeFromIndexes cl =
    do
        cr <- get
        let clId = clauseId cl
        let atc' = Map.delete clId (allFullClauses cr)
        let cbf' = CbFI.removeFromIndex cl (clausesByFormula cr)
        put cr{allFullClauses   = atc',
               clausesByFormula = cbf'}


-------------------------------------------------------------------------------
-- Show                                                                      --
-------------------------------------------------------------------------------

printClauseRepository :: ClauseRepositoryIO ()
printClauseRepository  =
    do
        printNew
        liftIO $ putStr "\n"
        printClauses
        liftIO $ putStr "\n"
        printInUse
        liftIO $ putStr "\n"

printNew :: ClauseRepositoryIO ()
printNew =
    do
        cr <- get
        liftIO $ printCommaSeparateHdr "New: { " (new cr)
        liftIO $ putStr " }"

printClauses :: ClauseRepositoryIO ()
printClauses = get >>= liftIO . print . clauses


printFamily :: FormulaFamily -> [FullClause] -> IO ()
printFamily fam clauses =
    do
        putStr "    "
        putStr . show $ fam
        putStr ": { "
        mapM_ (\cl -> print cl >> putStr "\n            ") clauses
        putStr "}\n"

printInUse :: ClauseRepositoryIO ()
printInUse =
    do
        inUseClauses <- gets $ IUCS.toList . inUse
        liftIO $ putStr "InUse: {\n"
        liftIO $ mapM_ (uncurry printFamily) inUseClauses
        liftIO $ putStr "}"
