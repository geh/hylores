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
    CRRecord, ClauseRepository, TaggedClause, ClauseId,
    initialClauseRepositoryFor,

    -- manipulators
    addToNew, addAllToNew, newToClauses, minInClauses, oldestInClauses,
    addToInUse, removeFromInUse,

    -- observers
    nextClauseId, sizeOfNew, nothingInNew, newContainsEmptyClause, nothingInClauses,
    candidatesTo,

    -- subsumption queries
    subsumes,

    -- other
    asIFormula, ClauseRepository.showSave, printClauseRepository,
    CCS.tag, CCS.asSelClause

) where

import Control.Monad.State (MonadState, MonadIO, get, gets, put, liftIO, unless)


{- Imported Own Types -}
import Base(qsortf, printCommaSeparateHdr)

import Formula

import SimpleClause (SimpleClause)
import qualified SimpleClause as SimpCl hiding (SimpleClause)

import FastClause (FastClause)
import qualified FastClause as FastCl hiding (FastClause)

import SelClause (SelFunc)
import qualified SelClause as SelCl hiding (SelClause, SelFunc)

import ComplClauseSet (ComplClauseSet, ComplexityParamStr, TaggedClause, ClauseId, Maybe2(..))
import qualified ComplClauseSet as CCS hiding (ComplClauseSet, ComplexityParamStr, TaggedClause,
                                               ClauseId, Maybe2(..))

import InUseClauseSet(InUseClauseSet)
import qualified InUseClauseSet as IUCS(newSet, add, remove, clausesByFamily,
                                        clausesByFamilies, toList, showSave)

import OrderedTree

import Fmap (FormRep,IFormula)
import qualified Fmap as FR hiding (FormRep,IFormula)

import RuleMetadata(RuleId(..), PremiseType(..))

type New     = [SimpleClause]
type Clauses = ComplClauseSet
type InUse   = InUseClauseSet

type ClauseRepository a   = forall m. forall b. (MonadState (CRRecord b) m) => m a
type ClauseRepositoryIO a   = forall m. forall b. (MonadIO m, MonadState (CRRecord b) m) => m a


data CRRecord a = CR{new      :: New,
                     clauses  :: Clauses,
                     inUse    :: InUse,
                     formRep  :: FormRep,
                     subsTree :: [OTree],
                     nextClId :: Int,
                     selFunc  :: SelFunc a}

{- emptyRep: Given

  - a complexity param string pan
  - a selection function s

  returns a new, empty, clause repository, with s as its selection function and
  p as the complexity filter of the Clauses set.
-}
emptyRep :: ComplexityParamStr -> SelFunc a -> CRRecord a
emptyRep p s = CR{new =[],
                  clauses = CCS.newSet p,
                  inUse = IUCS.newSet,
                  formRep = FR.emptyFR,
                  subsTree = emptyCR,
                  nextClId = 0,
                  selFunc = s}


--------------------------- Monadic Statistics functions follow ------------------------------


initialClauseRepositoryFor :: (MonadState (CRRecord a) m) => ComplexityParamStr -> SelFunc a -> (m b -> CRRecord a -> c) -> m b -> c
initialClauseRepositoryFor p s f = flip f $ emptyRep p s


-------------------------------------------------------------------------------
-- New clauses set                                                           --
-------------------------------------------------------------------------------

{- addToNew: Given

  - a SimpleClause cl
  - a ClauseRepository cr

  normalizes cl and adds it to New
-}

addToNew :: SimpleClause -> ClauseRepository ()
addToNew cl = do
                cr <- get
                let oldNew = new cr
                let cl' = SimpCl.normalizeClause cl
                let fr' = SimpCl.foldl FR.insertInRep (formRep cr)  cl'
                put cr{new = cl':oldNew, formRep = fr'}


{- addAllToNew: Given

  - a list of SimpleClauses
  - a ClauseRepository cr

  adds all the given clauses to New (using addToNew)
-}
addAllToNew :: [SimpleClause] -> ClauseRepository ()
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
newContainsEmptyClause = gets ((any SimpCl.isEmpty) . new)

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
  subsumed clauses are discarded.
-}
newToClauses :: ClauseRepository ()
newToClauses =
    do
        cr <- get
        let newAsFastCl       = map (FastCl.fromSimpleClause $ formRep cr) (new cr)
        let sizeCmp cl1 cl2   = compare (FastCl.size cl1) (FastCl.size cl2)
        let sortedNewAsFastCl = qsortf sizeCmp newAsFastCl
        put cr{new =[]}
        mapM_ addToClauses sortedNewAsFastCl

addToClauses :: FastClause -> ClauseRepository ()
addToClauses cl =
    do
        test <- subsumes cl
        unless test $ do
            cr <- get
            let next     = (nextClId cr) + 1
            let taggedCl = CCS.taggedClause next (SelCl.fromFastClause (selFunc cr) cl)
            let c'       = CCS.add taggedCl (clauses cr)
            let otl'     = insertOTL (subsTree cr) cl
            put cr{clauses= c', subsTree = otl', nextClId = next}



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
minInClauses :: ClauseRepository TaggedClause
minInClauses =
    do
        cr <- get
        let Just2 tc c' = CCS.minView (clauses cr)
        put cr{clauses = c'}
        return tc


{- oldestInClauses: Given

  - a ClauseRepository cr (with a non-empty Clauses set)

  returns the oldest clause in the Clauses set and removes it from Clauses
-}
oldestInClauses :: ClauseRepository TaggedClause
oldestInClauses =
    do
        cr <- get
        let Just2 tc c' = CCS.oldView (clauses cr)
        put cr{clauses = c'}
        return tc

-------------------------------------------------------------------------------
-- InUse clauses set                                                         --
-------------------------------------------------------------------------------

{- addToInUse: Given

  - a TaggedClause cl
  - a ClauseRepository cr

  adds cl to InUse. As a precondition, cl
  must have been formerly part of the clause repository (since it won't be
  added to the ordered tree list)
-}
addToInUse :: TaggedClause -> ClauseRepository ()
addToInUse tc =
    do
        cr <- get
        let iu' = IUCS.add tc (inUse cr)
        put cr{inUse = iu'}


{- removeFromInUse: Given

  - a TaggedClause cl
  - a ClauseRepository cr

  removes cl from the in-use set. it's assumed that cl is removed because it is
  subsumed by another clause in cr, so we don't remove it from the ordered tree list.
-}
removeFromInUse :: TaggedClause -> ClauseRepository ()
removeFromInUse tc =
    do
        cr <- get
        let iu' = IUCS.remove tc (inUse cr)
        put cr{inUse = iu'}


candidatesTo :: PremiseType -> RuleId -> ClauseRepository [TaggedClause]
candidatesTo pt rule = gets $ candidatesTo' pt rule . inUse

candidatesTo' :: PremiseType -> RuleId -> InUseClauseSet -> [TaggedClause]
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
  - a FastClause cl

  returns True iff cl is subsumed by a a clause in Clauses or InUse.
-}
subsumes :: FastClause -> ClauseRepository Bool
subsumes cl = gets (\cr -> setSubsCl (subsTree cr) cl)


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


printFamily :: FormulaFamily -> [TaggedClause] -> IO ()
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


showSave :: ClauseRepository String
showSave = gets (IUCS.showSave . inUse)
