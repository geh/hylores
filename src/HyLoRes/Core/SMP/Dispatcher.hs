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
import Data.Maybe ( Maybe (..), catMaybes )

import HyLo.Signature ( getSignature )

import HyLoRes.Clause             ( toAscFormulaList , size)
import HyLoRes.Clause.BasicClause ( BasicClause, mergeAllDiamonds)
import HyLoRes.Clause.FullClause  ( FullClause, ClauseId,
                                    distFormula, makeFullClause, doCase,
			            defaultIs, AtFormulaCases(..), opaqueClause )
import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.ClauseSet.InUse    ( InUseClauseSet, add, newSet )
import qualified HyLoRes.ClauseSet.InUse as IU

import HyLo.Signature  ( hasInv )

import HyLoRes.Util ( compareUsing )

import HyLoRes.Formula ( NomSym, At, Nom, Opaque, symbol, label, level, nomId,
			 subf, relSym, flatten, Diam)
import HyLoRes.Formula.NF  ( fromNF )
import HyLoRes.Formula.Rep ( FormRep )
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
                                StateT  DispatcherState (
                                IO)))) a}
    deriving (Functor, Monad, MonadLogger, MonadIO)


data DispatcherState = S{newClauses :: [BasicClause],
                         nextClId   :: ClauseId,
                         formRep    :: FormRep}

instance MonadState DispatcherState Dispatcher where
    get   = D (lift . lift . lift $ get)
    put s = D (lift . lift . lift $ put s)

hash :: NomSym -> Int
hash nom  = maybe (level nom) fromIntegral (nomId nom)

runDispatcher :: DispatcherChans
              -> LoggerCfg
              -> SelFunc
              -> [BasicClause]
              -> IO ()
runDispatcher chans lc sf init_cls = (`evalStateT` initialState)
                                   . (`runLoggerT` ("[D]: ", lc))
                                   . (`runReaderT` wc)
                                   . (`runReaderT` chans)
                                   . unD
                                   $ dispatcherLoop sf init_cls
    where wc = rangeSize . bounds $ toWorkers chans
          initialState = S{newClauses = [],
                           nextClId   = 0,
                           formRep    = FR.empty}

dispatcherLoop :: SelFunc -> [BasicClause] -> Dispatcher ()
dispatcherLoop sf  init_cls =
    do addAllToNew init_cls
       loopAux sf 0 0
       --
       sendStopToWorkers
       inuse <- getInUseFromWorkers
       mch <- channel dtoMain
       let init_sig = foldMap getSignature init_cls
       liftIO $ writeChan mch (SAT (buildHerbrandModel init_sig inuse ))

loopAux :: SelFunc -> Int -> Int -> Dispatcher ()
loopAux sf counter waiting =
    do (dispatched ,waiting') <- dispatchClauses waiting sf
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
           loopAux sf currently_waiting waiting'


dispatchClauses :: Int -> SelFunc -> Dispatcher (Int, Int)
dispatchClauses waiting sf =
    do new <- gets newClauses
       let sortedNew = sortBy (compareUsing size) new
       fullCls <- mapM (mkFullClause sf) sortedNew
       n <- workerCount
       ts <- channel toSubsumer
       liftIO $ writeChan ts (D2S_CLAUSES fullCls)
       fs <- channel fromSubsumer
       checked  <- do if (waiting > 0  || length fullCls > 0)
                         then do liftIO $ readChan fs
                         else return []
       let notEq = filter ( not .(isEq) )  checked
       --
       let cl = classifyListBy ((`mod` n) . hash . symbol . label . distFormula) notEq 
       let eq = filter ( isEq )  checked
       
       _ <- if (length eq > 0)
          	then sendToAllWorkers eq
		else return ()
       
       let inv =  catMaybes $ map asRelInv  checked
       let cl2 = classifyListBy ((`mod` n) . hash . thrd . flatten .  distFormula) inv

       mapM_ w (map (\(a,b) -> (fromIntegral a, b)) $ (Map.toList cl))
       mapM_ w (map (\(a,b) -> (fromIntegral a, (map opaqueClause b))) $ (Map.toList cl2))
       return $ ((length inv + length notEq + ((length eq ) * n )),waiting + length fullCls)
    where thrd (_,_,x) = x

isEq :: FullClause (At Nom Opaque) -> Bool
isEq cl =
   doCase cl (defaultIs (const False)){
          atNom     = \c -> if size c == 1
                           then True
			   else False
          }

asRelInv :: FullClause (At Nom Opaque) -> Maybe (FullClause (At Nom (Diam Nom)))
asRelInv cl =
   doCase cl (defaultIs (const Nothing)){
              atDiamNom = \c -> if hasInv (relSym . subf $ distFormula c) 
                           then Just c
                           else Nothing
          }

w ::  (WorkerId , [FullClause (At Nom Opaque)]) -> Dispatcher ()
w (n,clauses)  =
    do workers <- channel toWorkers
       liftIO $ writeChan (workers ! n) (D2W_CLAUSES (clauses) )
       log L_Comm $ concat ["Sent ", show (length $ (clauses)), " to Worker ", show n]

mkFullClause :: SelFunc
             -> BasicClause
             -> Dispatcher (FullClause (At Nom Opaque))
mkFullClause sf cl = do s <- get
                        put s{nextClId = 1 + nextClId s}
                        return $ makeFullClause (formRep s) sf (nextClId s) cl

readWorkerMsgs :: Dispatcher (Int, [BasicClause])
readWorkerMsgs = do workerChan <- channel fromWorkers
                    NEW p n <- liftIO $ readChan workerChan
                    return (p,n)

addToNew :: BasicClause -> Dispatcher ()
addToNew cl = do s <- get
                 let cl' = mergeAllDiamonds cl
                 let fs =  map fromNF (toAscFormulaList cl')
                 put s{formRep    = foldl' FR.insert (formRep s) fs,
                       newClauses = cl':newClauses s}


{- addAllToNew: Given

  - a list of BasicClauses
  - a ClauseSet cs

  adds all the given clauses to New (using addToNew)
-}
addAllToNew :: [BasicClause] -> Dispatcher ()
addAllToNew cls = do modify $ \s -> s{newClauses = []}
                     mapM_ addToNew cls


sendStopToWorkers :: Dispatcher ()
sendStopToWorkers =
    do n <- fromIntegral <$> workerCount
       forM_ [0..n-1] $ \workerId -> do
           workers <- channel toWorkers
           liftIO $ writeChan (workers ! workerId) GET_INUSE

sendToAllWorkers :: [FullClause (At Nom Opaque)] -> Dispatcher ()
sendToAllWorkers fcls =
    do n <- fromIntegral <$> workerCount
       forM_ [0..n-1] $ \workerId -> do
           workers <- channel toWorkers
           liftIO $ writeChan (workers ! workerId) (D2W_CLAUSES fcls)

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

workerCount :: Dispatcher WorkerCount
workerCount =  D $ lift ask

channel :: (DispatcherChans -> a) -> Dispatcher a
channel = D . asks
