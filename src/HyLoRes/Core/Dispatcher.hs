{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Core.Dispatcher( DispatcherChans(..), runDispatcher)

where

import Prelude hiding ( log )

import Control.Monad.State
import Control.Monad.Reader

import Control.Concurrent.Chan

import qualified Data.Map as Map
import Data.Array ( Array, (!), bounds, rangeSize )
import Data.List(foldl', sortBy)

import HyLoRes.Clause             ( toAscFormulaList , size)
import HyLoRes.Clause.BasicClause ( BasicClause, mergeAllDiamonds)
import HyLoRes.Clause.FullClause  ( FullClause, ClauseId,
                                    distFormula, makeFullClause )
import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.ClauseSet.InUse  (InUseClauseSet, add, newSet)
import qualified HyLoRes.ClauseSet.InUse as IU  
import HyLoRes.Util ( compareUsing )

import HyLoRes.Formula     ( IsOrdering, NomSymbol,
                             At, Nom, Opaque, symbol, label, level, nomId )
import HyLoRes.Formula.Rep ( FormRep, emptyFR, insertInRep )
import HyLoRes.Formula.NF  ( fromNF )
import qualified HyLoRes.Formula.Rep as FR

import HyLoRes.Util.Classify ( classifyListBy )

import HyLoRes.Core.Worker ( WorkerId )
import qualified HyLoRes.Core.Worker as Worker
import qualified HyLoRes.Core.Subsumer as Subsumer

import HyLoRes.Logger ( MonadLogger, LoggerT, runLoggerT, LoggerCfg, log, LoggerEvent(..) )

import HyLoRes.ModelGen ( buildHerbrandModel )

type MsgsToMain         cmp = Chan (Worker.Result cmp)
type MsgsToWorker       cmp = Worker.MsgsFromDispatcher cmp
type MsgsFromWorker     cmp = Worker.MsgsToDispatcher cmp
type ResultFromWorker   cmp = Worker.ResultToDispatcher cmp
type WorkerCount            = Int
type MsgsToSubsumer     cmp = Subsumer.MsgsFromDispatcher cmp
type MsgsFromSubsumer   cmp = Subsumer.MsgsToDispatcher cmp


data DispatcherChans cmp = DC{dtoMain            :: MsgsToMain cmp,
                              toWorkers          :: Array WorkerId (MsgsToWorker cmp),
                              fromWorkers        :: MsgsFromWorker  cmp,
                              fromWorkersResult  :: ResultFromWorker  cmp,
                              toSubsumer         :: MsgsToSubsumer  cmp,
                              fromSubsumer       :: MsgsFromSubsumer cmp}

newtype Dispatcher cmp a = D{unD :: ReaderT (DispatcherChans cmp) (
                                    ReaderT WorkerCount           (
                                    LoggerT                       (
                                    StateT  [BasicClause cmp]     (
                                    StateT  ClauseId              (
                                    StateT  (FormRep  cmp)        (
                                    StateT  (InUseClauseSet cmp)  (
                                    IO))))))) a}
    deriving (Functor, Monad, MonadLogger, MonadIO)


hash :: NomSymbol cmp -> Int
hash nom  = maybe (level nom) fromIntegral (nomId nom)

runDispatcher :: IsOrdering cmp
              => DispatcherChans cmp
              -> LoggerCfg
              -> SelFunc cmp
              -> [BasicClause cmp]
              -> IO ()
runDispatcher chans lc sf init_cls = (`evalStateT` newSet)
                                   . (`evalStateT` emptyFR)
                                   . (`evalStateT` 0)
                                   . (`evalStateT` [])
                                   . (`runLoggerT` ("[D]: ", lc))
                                   . (`runReaderT` wc)
                                   . (`runReaderT` chans)
                                   . unD
                                   $ dispatcherLoop sf init_cls
    where wc = rangeSize . bounds $ toWorkers chans

dispatcherLoop :: IsOrdering cmp => SelFunc cmp -> [BasicClause cmp] -> Dispatcher cmp ()
dispatcherLoop sf  init_cls =
    do addAllToNew init_cls
       loopAux sf 0

       sendStopToWorkers
       inuse <- getInUseFromWorkers 
       mch <- channel dtoMain
       liftIO $ writeChan mch (Worker.SAT (buildHerbrandModel init_cls inuse ))

loopAux :: IsOrdering cmp => SelFunc cmp -> Int -> Dispatcher cmp ()
loopAux sf counter =
    do log L_Comm $ concat [" Counter: ",show counter]
       dispatched <- dispatchClauses sf
       if ((counter == 0)  && (dispatched == 0))
         then return ()
         else do
                 let counter' = counter + dispatched
                 log L_Comm $ concat [" Counter': ",show counter']
                 (processed, new') <- readWorkerMsgs
                 addAllToNew new'
                 let counter'' = counter' - processed
                 log L_Comm $ concat [" Counter'': ",show counter'']
                 if ((counter'' == 0)  && ((length new') == 0))
                    then return ()
                    else loopAux sf counter''


dispatchClauses :: IsOrdering cmp => SelFunc cmp -> Dispatcher cmp (Int)
dispatchClauses sf =
    do
        new <- newClauses
        let sortedNew = sortBy (compareUsing size) (new)
        fullCls <- mapM (mkFullClause sf) sortedNew
        n <- workerCount
        ts <- channel toSubsumer
        liftIO $ writeChan ts fullCls
        fs <- channel fromSubsumer
        emptyChan <- return False --liftIO $ isEmptyChan fs
        checked  <- do if (not emptyChan)
                          then do liftIO $ readChan fs
                          else return []

        let cl = classifyListBy ((`mod` n) . hash . symbol . label . distFormula) checked
        mapM_ w (Map.toList cl)
        return $ length checked


w ::  IsOrdering cmp
  =>  (WorkerId , [FullClause cmp (At Nom Opaque)])
  -> Dispatcher cmp ()
w (n,clauses)  =
    do workers <- channel toWorkers
       liftIO $ writeChan (workers ! n) (Worker.CLAUSES, clauses )

mkFullClause :: IsOrdering cmp
             => SelFunc cmp
             -> BasicClause cmp
             -> Dispatcher cmp (FullClause cmp (At Nom Opaque))
mkFullClause sf cl = do newClauseId <- nextClauseId
                        incClauseId
                        fr <- formRep
                        return $ makeFullClause fr sf newClauseId cl

readWorkerMsgs ::  IsOrdering cmp => Dispatcher cmp (Int, [BasicClause cmp])
readWorkerMsgs = do workerChan <- channel fromWorkers
                    (p, n) <- liftIO $ readChan workerChan
                    return (p,n)

addToNew :: IsOrdering cmp => BasicClause cmp -> Dispatcher cmp ()
addToNew cl = do                
                oldNew <- newClauses
                let cl' = mergeAllDiamonds cl
                let fs =  map fromNF (toAscFormulaList cl')
                fr <- formRep
                fr' <- return $ foldl' FR.insertInRep fr fs
                putFormRep fr'
                putNew (cl':oldNew)



{- addAllToNew: Given

  - a list of BasicClauses
  - a ClauseSet cs

  adds all the given clauses to New (using addToNew)
-}
addAllToNew :: IsOrdering cmp => [BasicClause cmp] -> Dispatcher cmp ()
addAllToNew cls = do putNew []
                     sequence_ (map addToNew cls)


sendStopToWorkers :: Dispatcher cmp ()
sendStopToWorkers = do n <- workerCount                     
                       forM_ [0..n-1] $ \workerId -> do
                            workers <- channel toWorkers
                            liftIO $ writeChan (workers ! workerId) (Worker.GET_INUSE, [])

getInUseFromWorkers :: IsOrdering cmp => Dispatcher cmp (InUseClauseSet cmp)
getInUseFromWorkers = do n <- workerCount
                         workerChan <- channel fromWorkersResult
                         clauses <- forM [1..n] $ \_ -> do
                                         liftIO $ readChan workerChan
                         let cls = foldl (++) [] clauses
                         mapM_ addToInUse cls
                         inUse

addToInUse :: IsOrdering cmp => FullClause cmp (At Nom Opaque) -> Dispatcher cmp ()
addToInUse cl = do iu <- inUse
                   putInUse $ IU.add cl iu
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

inUse :: Dispatcher cmp (InUseClauseSet cmp)
inUse =  D . lift . lift . lift . lift . lift . lift $ get

putInUse :: InUseClauseSet cmp -> Dispatcher cmp ()
putInUse = D . lift . lift . lift . lift . lift . lift . put

newClauses :: Dispatcher cmp [BasicClause cmp]
newClauses = D . lift . lift . lift $ get

putNew :: [BasicClause cmp] -> Dispatcher cmp ()
putNew = D . lift . lift . lift . put

channel :: (DispatcherChans cmp ->a) -> Dispatcher cmp a
channel = D . asks
