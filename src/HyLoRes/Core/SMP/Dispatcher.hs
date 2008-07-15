{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Core.SMP.Dispatcher( DispatcherChans(..), runDispatcher,
                                    DispatchAlgorithm (..), fromDispatchAlgString )

where

import Prelude hiding ( log )

import Control.Monad.State
import Control.Monad.Reader

import Control.Concurrent.Chan

import Control.Applicative ( (<$>) )

import qualified Data.Map as Map

import Data.Array    ( Array, (!), bounds, rangeSize )
import Data.List     (foldl', sortBy, partition)
import Data.Foldable ( foldMap )
import Data.Maybe    ( Maybe (..), catMaybes )

import HyLo.Signature ( getSignature )

import HyLoRes.Clause             ( toAscFormulaList , size)
import HyLoRes.Clause.BasicClause ( BasicClause, mergeAllDiamonds)
import HyLoRes.Clause.FullClause  ( FullClause, ClauseId,
                                    distFormula, makeFullClause,
                                    specialize,
                                    opaqueClause )
import HyLo.Formula.NNF.TypeLevel ( Spec(..) )
import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.ClauseSet.InUse    ( InUseClauseSet, add, newSet )
import qualified HyLoRes.ClauseSet.InUse as IU

import HyLoRes.Util         ( compareUsing )
import HyLoRes.Util.Timeout ( TimeoutSignal, isTimeout )

import HyLoRes.Formula ( NomSym, At, Nom, Opaque, symbol, label, 
			 flatten, Diam, level, nomId)

import HyLoRes.Formula.NF  ( fromNF )
import HyLoRes.Formula.Rep ( FormRep )
import qualified HyLoRes.Formula.Rep as FR

import HyLoRes.Util.Classify ( classifyListByM )

import HyLoRes.Core.Worker.Base ( Result (..) )

import HyLoRes.Core.SMP.Base ( WorkerId (..), workerIdToInt,
                               ChDispatcherToMain,
                               ChWorkerToDispatcher,   ChDispatcherToWorker,
                               MsgDispatcherToWorker(..),
                               MsgWorkerToDispatcher(..) )

import HyLoRes.Logger ( MonadLogger, LoggerT, runLoggerT, LoggerCfg,
                        log, LoggerEvent(..) )

import HyLoRes.ModelGen ( buildHerbrandModel )

type DispatchFunc = NomSym -> Dispatcher (WorkerId)

type NomWorkerMap = Map.Map NomSym WorkerId

data DispatchAlgorithm = HASH | RROBIN 

data DispatcherChans = DC{dtoMain      :: ChDispatcherToMain,
                          toWorkers    :: Array WorkerId ChDispatcherToWorker,
                          fromWorkers  :: ChWorkerToDispatcher}

data DispatcherEnv = E{dispatcherChans :: DispatcherChans,
                       workerCount     :: Int,
                       timeout_signal  :: TimeoutSignal,
                       dispatchFunc    :: DispatchFunc}

newtype Dispatcher a = D{unD :: ReaderT DispatcherEnv   (
                                LoggerT                 (
                                StateT  DispatcherState (
                                IO))) a}
    deriving (Functor, Monad, MonadLogger, MonadIO)

instance MonadReader DispatcherEnv Dispatcher where
    ask   = D ask
    local r (D m) = D (local r m)


data DispatcherState = S{newClauses :: [BasicClause],
                         nextClId   :: ClauseId,
                         formRep    :: FormRep,
                         workerMap  :: NomWorkerMap,
                         nextWorker :: WorkerId}

instance MonadState DispatcherState Dispatcher where
    get   = D (lift . lift $ get)
    put s = D (lift . lift $ put s)


runDispatcher :: DispatcherChans
              -> LoggerCfg
              -> SelFunc
              -> [BasicClause]
              -> TimeoutSignal
              -> DispatchAlgorithm
              -> IO ()
runDispatcher chans lc sf init_cls ts da
    = (`evalStateT` initialState)
    . (`runLoggerT` ("[D]: ", lc))
    . (`runReaderT` env)
    . unD
    $ dispatcherLoop sf init_cls
    --
    where env = E{dispatcherChans = chans,
                  workerCount     = rangeSize . bounds $ toWorkers chans,
                  timeout_signal  = ts,
                  dispatchFunc    = selectAlg (workerCount env) da}
          --
          initialState = S{newClauses = [],
                           nextClId   = 0,
                           formRep    = FR.empty,
                           workerMap  = Map.empty,
                           nextWorker = 0}
fromDispatchAlgString :: String -> DispatchAlgorithm
fromDispatchAlgString "HASH" = HASH
fromDispatchAlgString "RROBIN" = RROBIN
fromDispatchAlgString _ = undefined

selectAlg :: Int -> DispatchAlgorithm -> DispatchFunc
selectAlg n HASH = hash n
selectAlg n RROBIN = rrobin n

hash ::  Int -> NomSym -> Dispatcher (WorkerId)
hash n nom  = do let wId = maybe (level nom) fromIntegral (nomId nom)
		 return $ W (mod wId n)
rrobin :: Int -> NomSym -> Dispatcher (WorkerId)
rrobin n nom = do s <- get
                  let i = Map.findWithDefault (-1) nom (workerMap s)
                  if (not (i == -1))
                    then return $ i
                    else do let nw = workerIdToInt $ nextWorker s
                            put s{nextWorker = W ( mod (nw + 1) n),
                                  workerMap = Map.insert nom (W nw) (workerMap s) }
                            return $ W nw
 
dispatcherLoop :: SelFunc -> [BasicClause] -> Dispatcher ()
dispatcherLoop sf init_cls =
    do addAllToNew init_cls
       wasSAT <- loopAux sf 0 0
       --
       sendStopToWorkers
       response <- if wasSAT
                      then do inuse <- getInUseFromWorkers
                              let init_sig = foldMap getSignature init_cls
                              return (SAT (buildHerbrandModel init_sig inuse ))
                      --
                      else return INTERRUPTED
       --
       mch <- channel dtoMain
       liftIO $ writeChan mch response

loopAux :: SelFunc -> Int -> Int -> Dispatcher Bool
loopAux sf counter waiting =
    do timeout <- isTimeout =<< asks timeout_signal
       if timeout
          then return False
          else do (dispatched, waiting') <- dispatchClauses waiting sf
                  log L_Comm $ concat [show dispatched, " more clauses dispatched"]
                  --
                  if (counter + dispatched > 0)
                     then do (processed, new) <- readWorkerMsgs
                             let num_received = length new
                             --
                             log L_Comm $ concat [show processed, " clauses processed by workers, ",
                                                  show num_received, " new clauses received"]
                             --
                             addAllToNew new
                             let currently_waiting = counter + dispatched - processed
                             log L_Comm $ concat ["Currently waiting for ", show currently_waiting,
                                                  " clauses, and ",
                                                  show $ length new, " to dispatch"]
                             --
                             if (currently_waiting > 0 || length new > 0)
                                then loopAux sf currently_waiting waiting'
                                else return True
                     else return True


dispatchClauses :: Int -> SelFunc -> Dispatcher (Int, Int)
dispatchClauses waiting sf =
    do new <- gets newClauses
       let sortedNew = sortBy (compareUsing size) new
       fullCls <- mapM (mkFullClause sf) sortedNew
       n <- asks workerCount
       df <- asks dispatchFunc
       let (eq, notEq)  = partition isEq fullCls 
       --
       cl <-  classifyListByM  ( df . symbol . label . distFormula) notEq

       when (not . null $ eq) $
            sendToAllWorkers eq

       let diam =  catMaybes $ map asRelDiam  notEq
       
       cl2 <- classifyListByM (df . thrd . flatten .  distFormula) diam

       mapM_ w (map (\(a,b) -> (a, b)) $ (Map.toList cl))
       mapM_ w (map (\(a,b) -> (a, (map opaqueClause b))) $ (Map.toList cl2))
       let dispatched = (length diam + length notEq + ((length eq ) * n ))
       return $ (dispatched,waiting + dispatched)
    where thrd (_, _, x) = x

w ::  (WorkerId , [FullClause (At Nom Opaque)]) -> Dispatcher ()
w (n,clauses)  =
    do workers <- channel toWorkers
       liftIO $ writeChan (workers ! n) (D2W_CLAUSES (clauses) )
       log L_Comm $ concat ["Sent ", show (length $ (clauses)), " to Worker ", show n]

isEq :: FullClause (At Nom Opaque) -> Bool
isEq cl = case specialize cl of { AtNom c -> size c == 1; _ -> False }

asRelDiam :: FullClause (At Nom Opaque) -> Maybe (FullClause (At Nom (Diam Nom)))
asRelDiam cl = case specialize cl of { AtDiamNom c -> Just c; _ -> Nothing }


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
    do n <- fromIntegral <$> (asks workerCount)
       forM_ [0..n-1] $ \workerId -> do
           workers <- channel toWorkers
           liftIO $ writeChan (workers ! workerId) GET_INUSE

sendToAllWorkers :: [FullClause (At Nom Opaque)] -> Dispatcher ()
sendToAllWorkers fcls =
    do n <- fromIntegral <$> (asks workerCount)
       forM_ [0..n-1] $ \workerId -> do
           workers <- channel toWorkers
           liftIO $ writeChan (workers ! workerId) (D2W_CLAUSES fcls)

getInUseFromWorkers :: Dispatcher InUseClauseSet
getInUseFromWorkers =
    do n <- (asks workerCount)
       workerChan <- channel fromWorkers
       clauses <- forM [1..n] $ \_ -> do
                    INUSE cls <- liftIO $ readChan workerChan
                    return cls
       let cls = foldl (++) [] clauses
       return $ execState(mapM_ addToInUse cls) newSet


addToInUse ::FullClause (At Nom Opaque) -> State InUseClauseSet ()
addToInUse cl = do iu <- get
                   put $ IU.add cl iu

channel :: (DispatcherChans -> a) -> Dispatcher a
channel f = asks (f . dispatcherChans)
