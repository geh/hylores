----------------------------------------------------
--                                                --
-- ClausesClauseSet.hs:                             --
-- A set of FullClauses ordered by complexity.    --
-- They can also be retrieved by age              --
--                                                --
----------------------------------------------------

{-
Copyright (C) HyLoRes 2002-2006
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

module ClausesClauseSet (
    -- types
    ClausesClauseSet, ComplexityParamStr,

    -- constructors
    newSet,

    -- manipulators
    add, removeById, minView, oldView,

    -- observers
    isEmpty, size, containsClause,

    -- QuickCheck tests
    prop_sameAsRefImpl
) where

import Test.QuickCheck(Arbitrary(..), sized, elements, oneof)

import Control.Monad(when, guard, liftM)
import Control.Monad.State(State, runState, get, put, gets, modify)

import Data.List(foldl', sort, sortBy, insert, delete)

import Data.Map(Map)
import qualified Data.Map as Map(empty, insert, delete, update,
                                 updateMin, deleteFindMin,
                                  lookup, elems)

import Data.IntMap(IntMap)
import qualified Data.IntMap as IMap(empty, insert, delete,
                                     lookup, member, null, size)

import Data.Queue(Queue, addToQueue, deQueue, listToQueue, queueToList)

import Base(commaSeparateHdr, compareUsing, adjustOrInsert, filterFirst)
import FormulaFamily(isABox, isAComplexDia)
import Formula(family, countAtoms, formulaDepth, level, prefix)

import qualified Clause as C(Clause(..))
import FullClause(FullClause, ClauseId, clauseId, distFormula)

{- Declared Types -}

type ClauseComplexity = [Int]
type ComplexityParamStr = String

type Age = Int


data ClausesClauseSet = CCS{queuesByComplexity :: Map ClauseComplexity (Queue (FullClause, Age)),
                            clauseDataByAge    :: Map Age (ClauseId, ClauseComplexity),   -- can't use IntMap because it lacks findMin-related functions!
                            clauseDataById     :: IntMap  (Age, ClauseComplexity),
                            nextTimestamp      :: Age,
                            complexityOf       :: FullClause -> ClauseComplexity}

instance Show ClausesClauseSet where
    show  ccs = (commaSeparateHdr "Clauses: { " (asFullClauseList ccs)) ++ " }"

asFullClauseList :: ClausesClauseSet -> [FullClause]
asFullClauseList = map fst . concatMap queueToList  . Map.elems . queuesByComplexity


newSet :: ComplexityParamStr -> ClausesClauseSet
newSet p = CCS{queuesByComplexity = Map.empty,
               clauseDataByAge    = Map.empty,
               clauseDataById     = IMap.empty,
               nextTimestamp      = 0,
               complexityOf       = buildComplexity p}

add :: FullClause -> ClausesClauseSet -> ClausesClauseSet
add cl ccs = ccs{queuesByComplexity = adjustOrInsert addCl c newQueue qbc,
                 clauseDataByAge    = Map.insert ts (clId, c) dba,
                 clauseDataById     = IMap.insert (clauseId cl) (ts, c) dbi,
                 nextTimestamp      = ts + 1}
        where addCl    = flip addToQueue (cl, ts)
              c        = complexityOf ccs cl
              newQueue = listToQueue [(cl, ts)]
              qbc      = queuesByComplexity ccs
              dba      = clauseDataByAge ccs
              dbi      = clauseDataById ccs
              ts       = nextTimestamp ccs
              clId     = clauseId cl


minView :: ClausesClauseSet -> Maybe (FullClause, ClausesClauseSet)
minView ccs = do
                guard (not . isEmpty $ ccs)
                --
                let qbc = queuesByComplexity ccs
                let cba = clauseDataByAge ccs
                let cbi = clauseDataById ccs
                --
                ((_, q), qbc')      <- return $! Map.deleteFindMin qbc
                ((minCl, age),  q') <- deQueue q
                --
                let ccs' = ccs{clauseDataByAge = Map.delete age cba,
                               clauseDataById  = IMap.delete (clauseId minCl) cbi}
                --
                if queueIsEmpty q'
                  then return $! (minCl, ccs'{queuesByComplexity = qbc'})
                  else return $! (minCl, ccs'{queuesByComplexity = Map.updateMin (const (Just q')) qbc})



oldView :: ClausesClauseSet -> Maybe (FullClause, ClausesClauseSet)
oldView ccs = do
                guard (not . isEmpty $ ccs)
                --
                let qbc = queuesByComplexity ccs
                let cba = clauseDataByAge ccs
                let cbi = clauseDataById ccs
                --
                ((_, (i,c)), cba') <- return $! Map.deleteFindMin cba
                q                  <- Map.lookup c qbc
                ((oldCl,_), q')    <- deQueue q
                --
                let ccs' = ccs{clauseDataByAge = cba',
                               clauseDataById  = IMap.delete i cbi}
                if queueIsEmpty q'
                    then return $! (oldCl, ccs'{queuesByComplexity = Map.delete c qbc})
                    else return $! (oldCl, ccs'{queuesByComplexity = Map.insert c q' qbc})


queueIsEmpty :: Queue a -> Bool
queueIsEmpty = null . queueToList

removeUpdate :: ClauseId -> Queue (FullClause, Age) -> Maybe (Queue (FullClause, Age))
removeUpdate clId q =
    do
        let newList = filterFirst ((clId ==) . clauseId . fst) . queueToList $ q
        guard (not . null $ newList)
        return $ listToQueue newList

removeById :: ClauseId -> ClausesClauseSet -> ClausesClauseSet
removeById clId ccs = ccs{queuesByComplexity = qbc',
                          clauseDataByAge    = cba',
                          clauseDataById     = cbi'}
    where mac  = IMap.lookup clId cbi
          cba  = clauseDataByAge ccs
          cba' = maybe cba (\(a,_) -> Map.delete a cba) mac
          cbi  = clauseDataById ccs
          cbi' = IMap.delete clId cbi
          qbc  = queuesByComplexity ccs
          qbc' = maybe qbc (\(_,c) -> Map.update (removeUpdate clId) c qbc) mac

containsClause :: ClauseId -> ClausesClauseSet -> Bool
containsClause clId = IMap.member clId . clauseDataById

isEmpty :: ClausesClauseSet -> Bool
isEmpty = IMap.null . clauseDataById


size :: ClausesClauseSet -> Int
size = IMap.size . clauseDataById


{------------------------------------------------------------}
{- Complexity calculation                                   -}
{------------------------------------------------------------}

{- buildComplexity: Given

 - a ComplexityParamStr p, i.e. a String formed of 's', 'v', 'V',
   'd', 'D', 'l', 'L', 'M', 'B'; the clause will be priorized according
   to this key:

   + 's' means the size of the clause,
   + 'v' means the sum of the number of [not necessarily distinct] atoms
     in the formulas of the clause,
   + 'V' means the number of [not necessarily distinct] atoms in
         the distinguished formula
   + 'd' means the maximum modalDepth of a formula,
   + 'D' means the modalDepth of the distinguished formula,
   + 'l' means the minimum level of the prefix of a formula in the clause
   + 'L' means the level of the prefix of the distinguished formula (the
      smaller the level, the bigger the priority)
   + 'M' means '1' if the distinguished formula is of the form @_n<>A and
      A is not a nominal, or '0' otherwise
   + 'B' means '1' if the distinguished formula is of the form @_n[]A, or
      '0' otherwise

 - a FullClause c

  returns the ClauseComplexity of c parameterized by p.
-}
buildComplexity :: ComplexityParamStr -> FullClause -> ClauseComplexity
buildComplexity p c = map c2v p
           where c2v 's' = C.size c
                 c2v 'v' = foldl' (flip $ (+) . countAtoms) 0 (C.toFormulaList c)
                 c2v 'V' = countAtoms distF
                 c2v 'd' = foldl' (flip $ max . formulaDepth) 0 (C.toFormulaList c)
                 c2v 'D' = formulaDepth  distF
                 c2v 'l' = foldl' (flip $ max . level . prefix) 0 (C.toFormulaList c)
                 c2v 'L' = (level . prefix) distF
                 c2v 'M' = if (isAComplexDia . family $ distF)
                               then 1
                               else 0
                 c2v 'B' = if ( isABox . family $ distF )
                                then 1
                                else 0
                 c2v _   = error "Error in string specifying order for selection of given clause\n."
                 distF   = distFormula c

-----------------------------------------------------
-- QuickCheck stuff
-----------------------------------------------------

prop_sameAsRefImpl :: RandomComplexityStr -> [TestAction] -> Bool
prop_sameAsRefImpl rcs actions = resultsCCS == resultsL &&
                                 sort (asFullClauseList ccs) == sort (asFullClauseListL ref)
    where compl       = unRCS rcs
          (resultsCCS, ccs) = runActions action  actions (newSet compl)
          (resultsL,   ref) = runActions actionL actions (newSetL compl)

newtype RandomComplexityStr = RCS{unRCS:: ComplexityParamStr} deriving Show

instance Arbitrary RandomComplexityStr where
    arbitrary   = liftM RCS $ sized (\n -> sequence . replicate n $ elements "svVdDlLMB")
    coarbitrary = undefined

data TestAction = Add FullClause
                | MinView
                | OldView
                | Remove Int
                | IsEmpty
                | Size
                deriving Show

instance Arbitrary TestAction where
    arbitrary = oneof [liftM Add arbitrary,
                       return MinView,
                       return OldView,
                       liftM Remove arbitrary,
                       return IsEmpty,
                       return Size]
    coarbitrary = undefined

data ActionResult = Void
                    | V (Maybe FullClause)
                    | B Bool
                    | I Int
                    deriving(Eq, Show)

runView :: (a -> Maybe (FullClause, a)) -> State a (Maybe FullClause)
runView f = do
              cs <- get
              case f cs of
                  Nothing       -> return Nothing
                  Just (c, cs') -> put cs' >> return (Just c)

action :: TestAction -> State ClausesClauseSet ActionResult
action (Add cl)   = do
                        b <- gets (containsClause $ clauseId cl)
                        when (not b) $ do
                            modify (add cl)
                            return ()
                        return (B b)
action  MinView   = runView minView       >>= return . V
action  OldView   = runView oldView       >>= return . V
action (Remove i) = modify (removeById i) >>  return Void
action  IsEmpty   = gets isEmpty          >>= return . B
action  Size      = gets size             >>= return . I


runActions :: (TestAction -> State a ActionResult) -> [TestAction] -> a -> ([ActionResult], a)
runActions f as = runState (mapM f as)


{- Inefficient reference implementation based on a list;
   used to quickCheck functionality -}

type RefImpl = (FullClause -> ClauseComplexity, [(ClauseComplexity, Order, FullClause)])
type Order = Int

newSetL :: ComplexityParamStr -> RefImpl
newSetL s = (buildComplexity s, [])

addL :: FullClause -> RefImpl -> RefImpl
addL cl (f, xs) = (f, insert (f cl, newer + 1, cl) xs)
    where newer = foldl' (flip $ max . snd2) 0 xs

minViewL :: RefImpl -> Maybe (FullClause, RefImpl)
minViewL (_, [])     = Nothing
minViewL (f, (x:xs)) = Just (thr2 x, (f, xs))

oldViewL :: RefImpl -> Maybe (FullClause, RefImpl)
oldViewL (_, []) = Nothing
oldViewL (f, xs) = let (x:_') = sortBy (compareUsing snd2) xs in Just (thr2 x, (f, delete x xs))

removeByIdL :: ClauseId -> RefImpl -> RefImpl
removeByIdL clId (f, xs) = (f, (filter ((clId /=) . clauseId . thr2) xs))

isEmptyL :: RefImpl -> Bool
isEmptyL (_, xs) = null xs

sizeL :: RefImpl -> Int
sizeL (_, xs) = length xs

asFullClauseListL :: RefImpl -> [FullClause]
asFullClauseListL (_, xs) = map thr2 xs

containsClauseL :: ClauseId -> RefImpl -> Bool
containsClauseL clId (_, xs) = clId `elem` map (clauseId . thr2) xs

snd2 :: (a, b, c) -> b
snd2 (_, x, _)  = x

thr2 :: (a, b, c) -> c
thr2 (_, _, x)  = x

actionL :: TestAction -> State RefImpl ActionResult
actionL (Add cl)   = do
                        b <- gets (containsClauseL $ clauseId cl)
                        when (not b) $ do
                            modify (addL cl)
                            return ()
                        return (B b)
actionL MinView    = runView minViewL       >>= return . V
actionL OldView    = runView oldViewL       >>= return . V
actionL (Remove i) = modify (removeByIdL i) >>  return Void
actionL IsEmpty    = gets isEmptyL          >>= return . B
actionL Size       = gets sizeL             >>= return . I