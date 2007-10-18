{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Core.Dispatcher( DispatcherChans(..), runDispatcher )

where

import Prelude hiding ( log )

import Control.Monad.State
import Control.Monad.Reader

import Control.Concurrent.Chan

import qualified Data.Map as Map
import Data.Array ( Array, (!), bounds, rangeSize )
import Data.List(foldl')


import HyLoRes.Clause             ( toAscFormulaList )
import HyLoRes.Clause.BasicClause ( BasicClause, mergeAllDiamonds)
import HyLoRes.Clause.FullClause  ( FullClause, ClauseId,
                                    distFormula, makeFullClause )
import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.ClauseSet.InUse    (newSet)

import HyLoRes.Formula     ( IsOrdering, NomSymbol,
                             At, Nom, Opaque, symbol, label, level, nomId )
import HyLoRes.Formula.Rep ( FormRep, emptyFR, insertInRep )
import HyLoRes.Formula.NF  ( fromNF )
import qualified HyLoRes.Formula.Rep as FR

import HyLoRes.Util.Classify ( classifyListBy, Classification )

import HyLoRes.Core.Worker ( WorkerId )
import qualified HyLoRes.Core.Worker as Worker

import HyLoRes.Logger ( MonadLogger, LoggerT, runLoggerT, LoggerCfg, log, LoggerEvent(..) )

import HyLoRes.ModelGen ( buildHerbrandModel )

type MsgsToMain         cmp = Chan (Worker.Result cmp)
type MsgsToWorker       cmp = Worker.MsgsFromDispatcher cmp
type MsgsFromWorker     cmp = Worker.MsgsToDispatcher cmp
type WorkerCount            = Int
type MsgsToSubsumer     cmp = Chan ([FullClause cmp (At Nom Opaque)])
type MsgsFromSubsumer   cmp = Chan ([FullClause cmp (At Nom Opaque)], [FullClause cmp (At Nom Opaque)])

data DispatcherChans cmp = DC{dtoMain      :: MsgsToMain cmp,
                              toWorkers    :: Array WorkerId (MsgsToWorker cmp),
                              fromWorkers  :: MsgsFromWorker  cmp,
                              toSubsumer   :: MsgsToSubsumer  cmp,
                              fromSubsumer :: MsgsFromSubsumer cmp}

newtype Dispatcher cmp a = D{unD :: ReaderT (DispatcherChans cmp) (
                                    ReaderT WorkerCount           (
                                    LoggerT                       (
                                    StateT  [BasicClause cmp]     (
                                    StateT  ClauseId              (
                                    StateT  (FormRep  cmp)        (
                                    IO)))))) a}
    deriving (Functor, Monad, MonadLogger, MonadIO)


hash :: NomSymbol cmp -> Int
hash nom  = maybe (level nom) fromIntegral (nomId nom)

runDispatcher :: IsOrdering cmp
              => DispatcherChans cmp
              -> LoggerCfg
              -> SelFunc cmp
              -> [BasicClause cmp]
              -> IO ()
runDispatcher chans lc sf init_cls = (`evalStateT` emptyFR)
                                   . (`evalStateT` 0)
                                   . (`evalStateT` init_cls)
                                   . (`runLoggerT` ("[D]: ", lc))
                                   . (`runReaderT` wc)
                                   . (`runReaderT` chans)
                                   . unD
                                   $ dispatcherLoop sf
    where wc = rangeSize . bounds $ toWorkers chans

dispatcherLoop :: IsOrdering cmp => SelFunc cmp -> Dispatcher cmp ()
dispatcherLoop sf =
    do loopAux sf 0
       mch <- channel dtoMain
       liftIO $ writeChan mch (Worker.SAT (buildHerbrandModel [] newSet ))

loopAux :: IsOrdering cmp => SelFunc cmp -> Int -> Dispatcher cmp ()
loopAux sf counter =
    do log L_Comm $ concat [" Counter: ",show counter]
       dispatchClauses sf
       new      <- newClauses
       let counter' =  counter + (length $ new)
       log L_Comm $ concat [" Counter': ",show counter']
       (processed, new') <- readWorkerMsgs
       putNew new'
       let counter'' = counter' - processed
       log L_Comm $ concat [" Counter'': ",show counter'']
       if ((counter'' == 0)  && ((length new') == 0))
         then return ()
         else loopAux sf counter''


dispatchClauses :: IsOrdering cmp => SelFunc cmp -> Dispatcher cmp ()
dispatchClauses sf =
    do
        new <- newClauses
        fullCls <- mapM (mkFullClause sf) new
        n <- workerCount
        ts <- channel toSubsumer
        liftIO $ writeChan ts fullCls
        let cf = classifyListBy ((`mod` n) . hash . symbol . label .
                                 distFormula) fullCls
        fs <- channel fromSubsumer
        emptyChan <- liftIO $ isEmptyChan fs
        subsumed <- do if (not emptyChan)
                         then do s <- liftIO $ readChan fs
                                 return s
                         else return ([])

        let sl = classifyListBy ((`mod` n) . hash . symbol . label . distFormula) subsumed
        let cl = classifyListBy ((`mod` n) . hash . symbol . label . distFormula) checked
        mapM_ (w cl sl) (Map.toList cf)


w ::  IsOrdering cmp
  => Classification WorkerId (FullClause cmp (At Nom Opaque))
  -> Classification WorkerId (FullClause cmp (At Nom Opaque))
  -> (WorkerId , [FullClause cmp (At Nom Opaque)])
  -> Dispatcher cmp ()
w checked subsumed (n,clauses)  =
    do workers <- channel toWorkers
       let s = Map.findWithDefault []  n subsumed
       let c = Map.findWithDefault []  n checked
       liftIO $ writeChan (workers ! n) (c, s, clauses)

mkFullClause :: IsOrdering cmp
             => SelFunc cmp
             -> BasicClause cmp
             -> Dispatcher cmp (FullClause cmp (At Nom Opaque))
mkFullClause sf cl = do newClauseId <- nextClauseId
                        incClauseId
                        let cl' = mergeAllDiamonds cl
                        let fs =  map fromNF (toAscFormulaList cl')
                        fr <- formRep
                        let fr' = foldl' FR.insertInRep fr fs
                        putFormRep fr'
                        return $ makeFullClause fr' sf newClauseId cl

readWorkerMsgs ::  IsOrdering cmp => Dispatcher cmp (Int, [BasicClause cmp])
readWorkerMsgs = do workerChan <- channel fromWorkers
                    liftIO $ readChan workerChan

{- nextClauseId:
  returns the next clause Id from the Dispatcher -}
nextClauseId :: Dispatcher cmp ClauseId
nextClauseId =  D . lift. lift . lift . lift $ get

incClauseId :: Dispatcher cmp ()
incClauseId = D . lift . lift . lift . lift $ modify (+ 1)

workerCount :: Dispatcher cmp WorkerCount
workerCount =  D $ lift ask

formRep :: Dispatcher cmp (FormRep cmp)
formRep =  D . lift . lift . lift . lift . lift $ get

putFormRep :: FormRep cmp -> Dispatcher cmp ()
putFormRep = D . lift . lift . lift . lift . lift . put

newClauses :: Dispatcher cmp [BasicClause cmp]
newClauses = D . lift . lift . lift $ get

putNew :: [BasicClause cmp] -> Dispatcher cmp ()
putNew = D . lift . lift . lift . put

channel :: (DispatcherChans cmp ->a) -> Dispatcher cmp a
channel = D . asks
