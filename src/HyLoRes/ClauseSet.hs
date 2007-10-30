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

import Data.List ( foldl' )

import Data.Foldable (any)
import qualified Data.Foldable as Foldable
import Data.EnumMap ( EnumMap, (!) )
import qualified Data.EnumMap as EMap
import Data.Map ( member, (!) )
import qualified Data.Map as Map

import HyLoRes.Formula ( IsOrdering, At, Nom, Opaque )
import HyLoRes.Formula.NF ( fromNF )

import HyLoRes.Clause             ( Clause(..) )
import HyLoRes.Clause.BasicClause ( BasicClause, mergeAllDiamonds )
import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.Clause.FullClause  ( FullClause, ClauseId,
                                    clauseId, opaqueClause )

import HyLoRes.ClauseSet.Clauses ( ClausesClauseSet, ComplexityParamStr )
import qualified HyLoRes.ClauseSet.Clauses as CCS

import           HyLoRes.ClauseSet.InUse ( InUseClauseSet )
import qualified HyLoRes.ClauseSet.InUse as IU



type New     cmp = [BasicClause cmp]
type Clauses cmp = ClausesClauseSet cmp
type InUse   cmp = InUseClauseSet cmp

type ClauseSet    cmp a = forall m. (MonadState (CSRecord cmp) m) => m a

data ClauseLocation = Clauses | InUse

data CSRecord cmp  = CR{
    new              :: New cmp,
    clauses          :: Clauses cmp,
    inUse            :: InUse cmp,
    allFullClauses   :: EnumMap ClauseId (ClauseLocation,
                                          FullClause cmp (At Nom Opaque)),
    selFunc          :: SelFunc cmp}


{- emptyClauseSet: Given

  - a complexity param string pan
  - a selection function s

  returns a new, empty, clause repository, with s as its selection function and
  p as the complexity filter of the Clauses set.
-}
emptyClauseSet :: IsOrdering cmp
              => ComplexityParamStr
              -> SelFunc cmp
              -> CSRecord cmp
emptyClauseSet p s = CR{new              = [],
                        clauses          = CCS.newSet p,
                        inUse            = IU.newSet,
                        allFullClauses   = EMap.empty,
                        selFunc          = s}



initialClauseSetFor :: (MonadState (CSRecord cmp) m, IsOrdering cmp)
                    => ComplexityParamStr
                    -> SelFunc cmp
                    -> (m a -> (CSRecord cmp) -> b)
                    -> m a
                    -> b
initialClauseSetFor p s f = flip f $ emptyClauseSet p s


getAllFullClauses :: ClauseSet cmp [FullClause cmp (At Nom Opaque)]
getAllFullClauses = gets (map snd . EMap.elems . allFullClauses)

-------------------------------------------------------------------------------
-- New clauses set                                                           --
-------------------------------------------------------------------------------

{- addToNew: Given

  - a BasicClause cl
  - a ClauseSet cs

  merges all diamonds in cl and adds the result to cs.New
-}
addToNew :: IsOrdering cmp => BasicClause cmp -> ClauseSet cmp ()
addToNew cl = do
                cs <- get
                let oldNew = new cs
                put cs{new = cl:oldNew}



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


{- newContainsEmptyClause: Given

  - a ClauseSet cs

  returns True iff the New clauses set contains the empty clause
-}
newContainsEmptyClause :: IsOrdering cmp => ClauseSet cmp Bool
newContainsEmptyClause = gets (Foldable.any isEmpty . new)

{- sizeOfNew: Given
  - a ClauseSet cs

  returns the number of clauses in New
-}
sizeOfNew :: ClauseSet cmp Int
sizeOfNew = gets $ length . new


getNew :: ClauseSet cmp ([BasicClause cmp])
getNew = gets new

emptyNew :: ClauseSet cmp ()
emptyNew = do cs <- get
              put cs {new =[]}

-------------------------------------------------------------------------------
-- Clauses set                                                               --
-------------------------------------------------------------------------------

addAllToClauses :: IsOrdering cmp => [FullClause cmp (At Nom Opaque)] -> ClauseSet cmp (Int)
addAllToClauses cls = do 
                        l <- mapM addToClauses cls
                        return $ sum l

addToClauses :: IsOrdering cmp
             => FullClause cmp (At Nom Opaque)
             -> ClauseSet cmp (Int)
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


removeAllFromClauses :: [FullClause cmp (At Nom Opaque)] -> ClauseSet cmp (Int)
removeAllFromClauses cls = do cs <- get
                              let oldSize = CCS.size (clauses cs) 
                              mapM_ removeFromClauses cls
                              cs' <- get
                              let newSize = CCS.size (clauses cs')
                              return $ oldSize - newSize
 
removeFromClauses :: FullClause cmp (At Nom Opaque) -> ClauseSet cmp ()
removeFromClauses cl =
    do
        cs <- get
        put cs{clauses = CCS.removeById (clauseId cl) (clauses cs)}
        removeFromIndexes cl


removeFromIndexes :: FullClause cmp f -> ClauseSet cmp ()
removeFromIndexes cl =
    do
        cs <- get
        let clId = clauseId cl
        let atc' = EMap.delete clId (allFullClauses cs)
        put cs{allFullClauses   = atc'}


getClausesSize :: ClauseSet cmp (Int)
getClausesSize = do cls <- gets clauses                    
                    return $ (CCS.size cls)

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
addToInUse :: IsOrdering cmp => FullClause cmp (At Nom f) -> ClauseSet cmp ()
addToInUse cl =
    do
      cs      <- get
      put cs{inUse            = IU.add cl (inUse cs),
             allFullClauses   = EMap.insert (clauseId cl)
                                           (InUse, opaqueClause cl)
                                           (allFullClauses cs)
             }


removeAllFromInUse :: IsOrdering cmp => [FullClause cmp (At Nom f)] -> ClauseSet cmp ()
removeAllFromInUse cls = do mapM_ removeFromInUse cls



{- removeFromInUse: Given

  - a FullClause cl
  - a ClauseSet cs

  removes cl from the in-use set. it's assumed that cl is removed because it is
  subsumed by another clause in cs, so we don't remove it from the ordered tree list.
-}
removeFromInUse :: IsOrdering cmp
                => FullClause cmp (At Nom f)
                -> ClauseSet cmp ()
removeFromInUse cl =
    do
        cs <- get
        put cs{inUse = IU.remove cl (inUse cs)}
        removeFromIndexes cl


getInUse :: ClauseSet cmp (InUseClauseSet cmp)
getInUse = gets inUse


removeClauseById :: IsOrdering cmp => ClauseId -> ClauseSet cmp ()
removeClauseById clId =
    do
        (location, fullClause) <- gets $ (EMap.! clId) . allFullClauses
        case location of
            Clauses -> removeFromClauses fullClause
            InUse   -> removeFromInUse fullClause



-------------------------------------------------------------------------------
-- Show                                                                      --
-------------------------------------------------------------------------------

showClauseSet :: IsOrdering cmp => ClauseSet cmp String
showClauseSet  = do clausesAsStr <- (show . clauses) `liftM` get
                    inUseAsStr   <- (show . inUse)   `liftM` get
                    return $ unlines [clausesAsStr, "", inUseAsStr]
