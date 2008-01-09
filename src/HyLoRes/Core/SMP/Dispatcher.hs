{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Core.SMP.Dispatcher( DispatcherChans(..), runDispatcher)

where

import Prelude hiding ( log )

import Control.Monad.State
import Control.Monad.Reader

import Control.Concurrent.Chan

import Control.Applicative ( (<$>) )

import qualified Data.Map as Map

import Data.Array    ( Array, (!), bounds, rangeSize )
import Data.List     (foldl', sortBy)
import Data.Foldable ( foldMap )

import HyLo.Signature ( getSignature )

import HyLoRes.Clause             ( toAscFormulaList , size)
import HyLoRes.Clause.BasicClause ( BasicClause, mergeAllDiamonds)
import HyLoRes.Clause.FullClause  ( FullClause, ClauseId,
                                    distFormula, makeFullClause )
import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.ClauseSet.InUse    ( InUseClauseSet, add, newSet )
import qualified HyLoRes.ClauseSet.InUse as IU

import HyLoRes.Util ( compareUsing )

import HyLoRes.Formula ( NomSym, At, Nom, Opaque, symbol, label, level, nomId )
import HyLoRes.Formula.Rep ( FormRep, emptyFR, insertInRep )
import HyLoRes.Formula.NF  ( fromNF )
import qualified HyLoRes.Formula.Rep as FR

import HyLoRes.Util.Classify ( classifyListBy )

import HyLoRes.Core.Worker.Base ( Result (..) )

import HyLoRes.Core.SMP.Base ( WorkerId,
                               ChDispatcherToMain,
                               ChWorkerToDispatcher,   ChDispatcherToWorker,
                               ChSubsumerToDispatcher, ChDispatcherToSubsumer,
                               MsgDispatcherToWorker(..),
                               MsgDispatcherToSubsumer(..),
                               MsgWorkerToDispatcher(..) )

import HyLoRes.Logger ( MonadLogger, LoggerT, runLoggerT, LoggerCfg,
                        log, LoggerEvent(..) )

import HyLoRes.ModelGen ( buildHerbrandModel )


type WorkerCount = Int

data DispatcherChans = DC{dtoMain      :: ChDispatcherToMain,
                          toWorkers    :: Array WorkerId ChDispatcherToWorker,
                          fromWorkers  :: ChWorkerToDispatcher,
                          toSubsumer   :: ChDispatcherToSubsumer,
                          fromSubsumer :: ChSubsumerToDispatcher}

newtype Dispatcher a = D{unD :: ReaderT DispatcherChans (
                                ReaderT WorkerCount     (
                                LoggerT                 (
                                StateT  [BasicClause]   (
                                StateT  ClauseId        (
                                StateT  FormRep         (
                                IO)))))) a}
    deriving (Functor, Monad, MonadLogger, MonadIO)


hash :: NomSym -> Int
hash nom  = maybe (level nom) fromIntegral (nomId nom)

runDispatcher :: DispatcherChans
              -> LoggerCfg
              -> SelFunc
              -> [BasicClause]
              -> IO ()
runDispatcher chans lc sf init_cls = (`evalStateT` emptyFR)
                                   . (`evalStateT` 0)
                                   . (`evalStateT` [])
                                   . (`runLoggerT` ("[D]: ", lc))
                                   . (`runReaderT` wc)
                                   . (`runReaderT` chans)
                                   . unD
                                   $ dispatcherLoop sf init_cls
    where wc = rangeSize . bounds $ toWorkers chans

dispatcherLoop :: SelFunc -> [BasicClause] -> Dispatcher ()
dispatcherLoop sf  init_cls =
    do addAllToNew init_cls
       loopAux sf 0
       --
       sendStopToWorkers
       inuse <- getInUseFromWorkers
       mch <- channel dtoMain
       let init_sig = foldMap getSignature init_cls
       liftIO $ writeChan mch (SAT (buildHerbrandModel init_sig inuse ))

loopAux :: SelFunc -> Int -> Dispatcher ()
loopAux sf counter =
    do dispatched <- dispatchClauses sf
       log L_Comm $ concat [show dispatched, " more clauses dispatched"]
       --
       when (counter + dispatched > 0) $ do
         (processed, new) <- readWorkerMsgs
         let num_received = length new
         --
         log L_Comm $ concat [show processed, " clauses processed by workers, ",
                              show num_received, " new clauses received"]
         addAllToNew new
         let currently_waiting = counter + dispatched - processed
         log L_Comm $ concat ["Currently waiting for ", show currently_waiting,
                              " clauses, and ",
                              show $ length new, " to dispatch"]
         when (currently_waiting > 0 || length new > 0) $
           loopAux sf currently_waiting


dispatchClauses :: SelFunc -> Dispatcher Int
dispatchClauses sf =
    do new <- newClauses
       let sortedNew = sortBy (compareUsing size) (new)
       fullCls <- mapM (mkFullClause sf) sortedNew
       n <- workerCount
       ts <- channel toSubsumer
       liftIO $ writeChan ts (D2S_CLAUSES fullCls)
       fs <- channel fromSubsumer
       emptyChan <- return False --liftIO $ isEmptyChan fs
       checked  <- do if (not emptyChan)
                         then do liftIO $ readChan fs
                         else return []
       --
       let cl = classifyListBy ((`mod` n) . hash . symbol . label . distFormula) checked
       mapM_ w (map (\(a,b) -> (fromIntegral a, b)) $ Map.toList cl)
       return $ length checked

w ::  (WorkerId , [FullClause (At Nom Opaque)]) -> Dispatcher ()
w (n,clauses)  =
    do workers <- channel toWorkers
       liftIO $ writeChan (workers ! n) (D2W_CLAUSES clauses )

mkFullClause :: SelFunc
             -> BasicClause
             -> Dispatcher (FullClause (At Nom Opaque))
mkFullClause sf cl = do newClauseId <- nextClauseId
                        incClauseId
                        fr <- formRep
                        return $ makeFullClause fr sf newClauseId cl

readWorkerMsgs :: Dispatcher (Int, [BasicClause])
readWorkerMsgs = do workerChan <- channel fromWorkers
                    NEW p n <- liftIO $ readChan workerChan
                    return (p,n)

addToNew :: BasicClause -> Dispatcher ()
addToNew cl = do oldNew <- newClauses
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
addAllToNew :: [BasicClause] -> Dispatcher ()
addAllToNew cls = do putNew []
                     sequence_ (map addToNew cls)


sendStopToWorkers :: Dispatcher ()
sendStopToWorkers =
    do n <- fromIntegral <$> workerCount
       forM_ [0..n-1] $ \workerId -> do
           workers <- channel toWorkers
           liftIO $ writeChan (workers ! workerId) GET_INUSE

getInUseFromWorkers :: Dispatcher InUseClauseSet
getInUseFromWorkers =
    do n <- workerCount
       workerChan <- channel fromWorkers
       clauses <- forM [1..n] $ \_ -> do
                    INUSE cls <- liftIO $ readChan workerChan
                    return cls
       let cls = foldl (++) [] clauses
       return $ execState(mapM_ addToInUse cls) newSet


addToInUse ::FullClause (At Nom Opaque) -> State InUseClauseSet ()
addToInUse cl = do iu <- get
                   put $ IU.add cl iu
{- nextClauseId:
  returns the next clause Id from the Dispatcher -}
nextClauseId :: Dispatcher ClauseId
nextClauseId =  D . lift. lift . lift . lift $ get

incClauseId :: Dispatcher ()
incClauseId = D . lift . lift . lift . lift $ modify (+ 1)

workerCount :: Dispatcher WorkerCount
workerCount =  D $ lift ask

formRep :: Dispatcher FormRep
formRep =  D . lift . lift . lift . lift . lift $ get

putFormRep :: FormRep -> Dispatcher ()
putFormRep = D . lift . lift . lift . lift . lift . put

newClauses :: Dispatcher [BasicClause]
newClauses = D . lift . lift . lift $ get

putNew :: [BasicClause] -> Dispatcher ()
putNew = D . lift . lift . lift . put

channel :: (DispatcherChans -> a) -> Dispatcher a
channel = D . asks
