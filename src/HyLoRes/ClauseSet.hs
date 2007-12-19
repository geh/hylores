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
    CSRecord, ClauseSet, ClauseId,

    initialClauseSetFor,

    -- manipulators
    addToNew, addAllToNew, addAllToClauses, minInClauses, oldestInClauses,
    addToInUse, removeAllFromInUse, removeFromInUse, removeClauseById, emptyNew, removeAllFromClauses,

    -- observers
    sizeOfNew, nothingInNew, newContainsEmptyClause,
    nothingInClauses, getAllFullClauses, getClausesSize,

    -- in-use
    getInUse,

    getNew,

    showClauseSet
)

where

import Control.Monad ( liftM )
import Control.Monad.State ( MonadState, get, gets, put )

import Data.Foldable (any)
import qualified Data.Foldable as Foldable
import Data.EnumMap ( EnumMap, (!) )
import qualified Data.EnumMap as EMap
import Data.Map ( member, (!) )
import qualified Data.Map as Map

import HyLoRes.Formula ( At, Nom, Opaque )

import HyLoRes.Clause             ( Clause(..) )
import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.Clause.FullClause  ( FullClause, ClauseId,
                                    clauseId, opaqueClause )

import HyLoRes.ClauseSet.Clauses ( ClausesClauseSet, ComplexityParamStr )
import qualified HyLoRes.ClauseSet.Clauses as CCS

import           HyLoRes.ClauseSet.InUse ( InUseClauseSet )
import qualified HyLoRes.ClauseSet.InUse as IU



type New     = [BasicClause]
type Clauses = ClausesClauseSet
type InUse   = InUseClauseSet

type ClauseSet a = forall m. (MonadState CSRecord m) => m a

data ClauseLocation = Clauses | InUse

data CSRecord = CR{
    new            :: New,
    clauses        :: Clauses,
    inUse          :: InUse,
    allFullClauses :: EnumMap ClauseId (ClauseLocation,
                                        FullClause (At Nom Opaque)),
    selFunc        :: SelFunc}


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
                        allFullClauses   = EMap.empty,
                        selFunc          = s}

initialClauseSetFor :: MonadState CSRecord m
                    => ComplexityParamStr
                    -> SelFunc
                    -> (m a -> CSRecord -> b)
                    -> m a
                    -> b
initialClauseSetFor p s f = flip f $ emptyClauseSet p s


getAllFullClauses :: ClauseSet [FullClause (At Nom Opaque)]
getAllFullClauses = gets (map snd . EMap.elems . allFullClauses)

-------------------------------------------------------------------------------
-- New clauses set                                                           --
-------------------------------------------------------------------------------

{- addToNew: Given

  - a BasicClause cl
  - a ClauseSet cs

  merges all diamonds in cl and adds the result to cs.New
-}
addToNew :: BasicClause -> ClauseSet ()
addToNew cl = do cs <- get
                 let oldNew = new cs
                 put cs{new = cl:oldNew}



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


{- newContainsEmptyClause: Given

  - a ClauseSet cs

  returns True iff the New clauses set contains the empty clause
-}
newContainsEmptyClause :: ClauseSet Bool
newContainsEmptyClause = gets (Foldable.any isEmpty . new)

{- sizeOfNew: Given
  - a ClauseSet cs

  returns the number of clauses in New
-}
sizeOfNew :: ClauseSet Int
sizeOfNew = gets $ length . new


getNew :: ClauseSet [BasicClause]
getNew = gets new

emptyNew :: ClauseSet ()
emptyNew = do cs <- get
              put cs {new =[]}

-------------------------------------------------------------------------------
-- Clauses set                                                               --
-------------------------------------------------------------------------------

addAllToClauses :: [FullClause (At Nom Opaque)] -> ClauseSet Int
addAllToClauses cls = do l <- mapM addToClauses cls
                         return $ sum l

addToClauses :: FullClause (At Nom Opaque) -> ClauseSet Int
addToClauses fullCl =
    do
        cs             <- get
        let complexity = CCS.complexityOf (clauses cs) fullCl
        let exist = Map.member complexity (CCS.queuesByComplexity (clauses cs))
        if not exist then
           do put cs{clauses          = CCS.add fullCl (clauses cs),
                  allFullClauses   = EMap.insert (clauseId fullCl)
                                          (Clauses, fullCl)
                                          (allFullClauses cs)}
              return 0
           else do
                  let exist' = Foldable.any (f fullCl)   ((Map.!) (CCS.queuesByComplexity (clauses cs))  complexity)
                  if exist' then
                     return 1
                     else do put cs{clauses          = CCS.add fullCl (clauses cs),
                                    allFullClauses   = EMap.insert (clauseId fullCl)
                                                      (Clauses, fullCl)
                                                      (allFullClauses cs)}
                             return 0
      where f cl cl2 = toFormulaList cl == (toFormulaList . fst) cl2


removeAllFromClauses :: [FullClause (At Nom Opaque)] -> ClauseSet Int
removeAllFromClauses cls = do cs <- get
                              let oldSize = CCS.size (clauses cs)
                              mapM_ removeFromClauses cls
                              cs' <- get
                              let newSize = CCS.size (clauses cs')
                              return $ oldSize - newSize

removeFromClauses :: FullClause (At Nom Opaque) -> ClauseSet ()
removeFromClauses cl =
    do
        cs <- get
        put cs{clauses = CCS.removeById (clauseId cl) (clauses cs)}
        removeFromIndexes cl


removeFromIndexes :: FullClause f -> ClauseSet ()
removeFromIndexes cl =
    do
        cs <- get
        let clId = clauseId cl
        let atc' = EMap.delete clId (allFullClauses cs)
        put cs{allFullClauses   = atc'}


getClausesSize :: ClauseSet Int
getClausesSize = do cls <- gets clauses
                    return $ CCS.size cls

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
minInClauses :: ClauseSet (FullClause (At Nom Opaque))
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
oldestInClauses :: ClauseSet (FullClause (At Nom Opaque))
oldestInClauses =
    do
        cs            <- get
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
addToInUse :: FullClause (At Nom f) -> ClauseSet ()
addToInUse cl =
    do
      cs      <- get
      put cs{inUse            = IU.add cl (inUse cs),
             allFullClauses   = EMap.insert (clauseId cl)
                                           (InUse, opaqueClause cl)
                                           (allFullClauses cs)
             }


removeAllFromInUse :: [FullClause (At Nom f)] -> ClauseSet ()
removeAllFromInUse cls = do mapM_ removeFromInUse cls



{- removeFromInUse: Given

  - a FullClause cl
  - a ClauseSet cs

  removes cl from the in-use set. it's assumed that cl is removed because it is
  subsumed by another clause in cs, so we don't remove it from the subsumption
  trie
-}
removeFromInUse :: FullClause (At Nom f) -> ClauseSet ()
removeFromInUse cl =
    do
        cs <- get
        put cs{inUse = IU.remove cl (inUse cs)}
        removeFromIndexes cl


getInUse :: ClauseSet InUseClauseSet
getInUse = gets inUse


removeClauseById :: ClauseId -> ClauseSet ()
removeClauseById clId =
    do
        (location, fullClause) <- gets $ (EMap.! clId) . allFullClauses
        case location of
            Clauses -> removeFromClauses fullClause
            InUse   -> removeFromInUse fullClause



-------------------------------------------------------------------------------
-- Show                                                                      --
-------------------------------------------------------------------------------

showClauseSet :: ClauseSet String
showClauseSet  = do clausesAsStr <- (show          . clauses) `liftM` get
                    inUseAsStr   <- (IU.showPretty . inUse)   `liftM` get
                    return $ unlines [clausesAsStr, "", inUseAsStr]
