module HyLoRes.Core.Dispatcher(
        DispatcherChans(..),

        dispatcherLoop
)

where

import Control.Monad.State
import Control.Monad.Reader

import Control.Concurrent.Chan

import qualified Data.Map as Map
import Data.Array ( Array, (!) )
import Data.List(foldl')


import HyLoRes.Clause             ( toAscFormulaList )
import HyLoRes.Clause.BasicClause ( BasicClause, mergeAllDiamonds)
import HyLoRes.Clause.FullClause  ( FullClause, distFormula, makeFullClause, ClauseId)
import HyLoRes.Clause.SelFunction ( SelFunc )
import HyLoRes.ClauseSet.InUse (newSet)

import HyLoRes.Formula     ( IsOrdering, NomSymbol,
                             At, Nom, Opaque, symbol, label )
import HyLoRes.Formula.Rep ( insertInRep , FormRep)
import HyLoRes.Formula.NF  ( fromNF )
import qualified HyLoRes.Formula.Rep as FR

import HyLoRes.Util.Classify ( classifyListBy )

import HyLoRes.Core.Worker ( Result(..) )
import HyLoRes.ModelGen ( buildHerbrandModel )

type MsgsToMain         cmp = Chan (Result cmp)
type MsgsToWorker       cmp = Chan ([FullClause cmp (At Nom Opaque)], [FullClause cmp (At Nom Opaque)])
type MsgsFromWorker     cmp = Chan (Int, [BasicClause cmp])

data DispatcherChans cmp = DC{dtoMain     :: MsgsToMain cmp,
                              toWorkers   :: Array Int (MsgsToWorker cmp),
                              fromWorkers :: MsgsFromWorker cmp}

type Dispatcher cmp = ReaderT (DispatcherChans cmp) (
                      StateT  [BasicClause cmp] (
                      StateT  ClauseId (
                      StateT  (FormRep  cmp)
                      IO)))


hash :: NomSymbol cmp -> Int
hash _  = 0


dispatcherLoop :: IsOrdering cmp => SelFunc cmp -> Dispatcher cmp ()
dispatcherLoop sf = do (lift . lift) $ put 0
                       loopAux sf 0
                       mch <- asks dtoMain;                       
                       liftIO $ writeChan mch (SAT (buildHerbrandModel [] newSet ));

loopAux :: IsOrdering cmp => SelFunc cmp -> Int -> Dispatcher cmp ()
loopAux sf counter = do distribuirClausulas sf
                        new <- get
                        counter' <- return (counter + (length $ new));
                        liftIO $ print counter';
                        (processed, new') <- leerMensajesWorkers;
                        put new';
                        counter'' <- return (counter' - processed);
                        liftIO $ print counter'';
                        if ((counter'' == 0)  && (null new'))
                         then return ()
                         else loopAux sf counter''


distribuirClausulas :: IsOrdering cmp => SelFunc cmp -> Dispatcher cmp ()
distribuirClausulas sf =
    do
        liftIO $ print " Antes de distribuir "
        new <- get
        liftIO $ print new
        fullCls <- mapM (mkFullClause sf) new
        cf <- return (classifyListBy (hash . symbol . label . distFormula)
                                     fullCls)
        mapM_ (w []) (Map.elems cf)


w ::  IsOrdering cmp => [FullClause cmp (At Nom Opaque)] -> [FullClause cmp (At Nom Opaque)] -> Dispatcher cmp ()
w subsumed clauses  =
    do {
        workers <- asks toWorkers;
        liftIO $ print "clauses ----------";
        liftIO $ print clauses;
        liftIO $ writeChan
                  (workers ! ((hash . symbol . label . distFormula) . head $
                    clauses)) (subsumed,clauses);
       }


--mkFullClauses :: IsOrdering cmp => SelFunc cmp -> [BasicClause cmp] -> Dispatcher cmp ([FullClause cmp (At Nom Opaque)])
--mkFullClauses sf cls = do 
--                          newClauseId <- nextClauseId
--                          return (map (makeFullClause fr sf (nextClauseId >> return ()) cls))
--    where fr        = execState (mapM_ (modify . flip insertInRep . fromNF) all_forms) emptyFR
--          all_forms = concatMap toFormulaList cls

mkFullClause :: IsOrdering cmp => SelFunc cmp -> BasicClause cmp -> Dispatcher cmp (FullClause cmp (At Nom Opaque))
mkFullClause sf cl = do 
                          newClauseId <- nextClauseId
                          (lift . lift) $ put (newClauseId + 1)
                          let cl' = mergeAllDiamonds cl
                          let fs =  map fromNF (toAscFormulaList cl')
                          fr <- (lift . lift . lift) $ get
                          fr' <- return $ foldl' FR.insertInRep fr fs
                          (lift . lift . lift) $ put fr'
                          return (makeFullClause fr' sf newClauseId cl)

leerMensajesWorkers ::  IsOrdering cmp => Dispatcher cmp (Int, [BasicClause cmp])
leerMensajesWorkers = do 
                        workerChan <- asks fromWorkers
                        (p, n) <- leerWorker (workerChan)                        
                        return (p,n)

leerWorker :: MsgsFromWorker cmp -> Dispatcher cmp (Int, [BasicClause cmp])
leerWorker chan = do {
                      liftIO $ print "Antes de leer from worker";
--                      emptyChan <- liftIO $ isEmptyChan chan;
                      --if emptyChan then return (0,[]) else
                      liftIO $ readChan chan
                    }

{- nextClauseId:
  returns the next clause Id from the Dispatcher -}
nextClauseId :: Dispatcher cmp ClauseId
nextClauseId =  (lift . lift) $ get


