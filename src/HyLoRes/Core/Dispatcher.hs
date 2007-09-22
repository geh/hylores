module HyLoRes.Core.Dispatcher(
        dispatcherLoop,

        DispatcherData (..),

        dispatcherLoop
)

where

import HyLoRes.Clause.FullClause(FullClause, distFormula, makeFullClause)
import HyLoRes.Clause.SelFunction(nil, SelFunc, fromSelFuncString)
import HyLoRes.Clause.BasicClause(BasicClause)
import Control.Concurrent.Chan
import Data.Array
import Control.Monad
import Control.Monad.State
import Control.Monad.Reader
import HyLoRes.Formula
import HyLoRes.Formula.Rep(emptyFR, insertInRep)
import HyLoRes.Formula.NF(fromNF)
import qualified Data.Map as Map(empty, insertWith, elems, lookup, keys, singleton)
import HyLoRes.Util.Classify
import HyLoRes.Clause ( toFormulaList )
import HyLoRes.Core.Worker (Result(..))

type MsgsToMain         cmp = Chan (Result cmp)
type MsgsToWorker       cmp = Chan ([FullClause cmp (At Nom Opaque)], [FullClause cmp (At Nom Opaque)])
type MsgsFromWorker     cmp = Chan (Int, [BasicClause cmp])

data DispatcherData cmp = DD { 
                       dtoMain         :: MsgsToMain cmp,
                       toWorkers       :: Array Int (MsgsToWorker cmp),
                       fromWorkers     :: Array Int (MsgsFromWorker cmp)}

type Dispatcher cmp = ReaderT (DispatcherData cmp) (StateT [BasicClause cmp] IO) 


hash :: NomSymbol cmp -> Int
hash nom  = 1


dispatcherLoop :: IsOrdering cmp => SelFunc cmp -> Dispatcher cmp ()
dispatcherLoop sf = do loopAux sf 0
                       mch <- asks dtoMain;
                       liftIO $ writeChan mch UNSAT;
        
loopAux :: IsOrdering cmp => SelFunc cmp -> Int -> Dispatcher cmp ()
loopAux sf counter = do distribuirClausulas sf
                        new <- get
                        counter <- return (counter + (length $ new));
                        liftIO $ print counter;
                        (processed, new) <- leerMensajesWorkers;
                        put new;
                        counter <- return (counter - processed);
                        liftIO $ print counter;
                        if ((counter == 0)  && (null new))
                         then return ()
                         else loopAux sf counter
        

distribuirClausulas :: IsOrdering cmp => SelFunc cmp -> Dispatcher cmp ()
distribuirClausulas sf =
    do
        new <- get
        liftIO $ print new
        let fullCls = mkFullClauses sf new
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


mkFullClauses :: IsOrdering cmp => SelFunc cmp -> [BasicClause cmp] -> [FullClause cmp (At Nom Opaque)]
mkFullClauses sf cls = map (makeFullClause fr sf 34) cls
    where fr        = execState (mapM_ (modify . flip insertInRep . fromNF) all_forms) emptyFR
          all_forms = concatMap toFormulaList cls

leerMensajesWorkers ::  IsOrdering cmp => Dispatcher cmp (Int, [BasicClause cmp])
leerMensajesWorkers = do {
                               processed <- return 0;
                               new <- return ([]);
                               workers <- asks fromWorkers;
                               a <- forM (indices workers) $ \i ->
                                  do {(p, n) <- leerWorker (workers ! i );
                                        processed <- return (processed + p);
                                        new <- return (new ++ n);
                                        return (processed,new)
                                    };   
                               liftIO $ print "Processed:";
                               b <- return (foldr joinList (0,[]) a);
                               liftIO $ print (b);
                               return b
                            }

joinList :: (Int, [BasicClause cmp]) -> (Int, [BasicClause cmp]) -> (Int, [BasicClause cmp])
joinList p1 p2 = (fst p1 + fst p2, snd p1 ++ snd p2)                            
                                
leerWorker :: MsgsFromWorker cmp -> Dispatcher cmp (Int, [BasicClause cmp])
leerWorker chan = do {
                      liftIO $ print "Antes de leer from worker";
                      emptyChan <- liftIO $ isEmptyChan chan;
                      if emptyChan then return (0,[]) else
                        liftIO $ readChan chan
                    }



