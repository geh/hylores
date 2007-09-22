module HyLoRes.Core.Worker(

       WorkerData (..), Worker,  workerLoop, Result (..)
)

where

import Control.Concurrent.Chan
import Control.Monad.State
import Control.Monad.Reader
import HyLoRes.Clause.FullClause(FullClause)
import HyLoRes.Clause.SelFunction(SelFunc)
import HyLoRes.Formula
import HyLoRes.Clause.BasicClause(BasicClause)
import HyLoRes.ModelGen ( HerbrandModel )




type MsgsToMain         cmp = Chan (Result cmp)
type MsgsFromDispatcher cmp = Chan ([FullClause cmp (At Nom Opaque)], [FullClause cmp (At Nom Opaque)])
type MsgsToDispatcher   cmp = Chan (Int, [BasicClause cmp])


data Result cmp = SAT (HerbrandModel cmp) | UNSAT | TIMEOUT

data WorkerData cmp = WD { toMain         :: MsgsToMain cmp,
                       fromDispatcher :: MsgsFromDispatcher cmp ,
                       toDispatcher   :: MsgsToDispatcher cmp}

type Worker cmp = ReaderT (WorkerData cmp ) IO

workerLoop :: IsOrdering cmp => SelFunc cmp -> Worker cmp ()
workerLoop sf = do workerLoopAux 0 []
  

workerLoopAux :: IsOrdering cmp => Int -> [FullClause cmp (At Nom Opaque)] -> Worker cmp ()
workerLoopAux processed clauses = do liftIO $ putStr "Antes leer worker";
                                     fdch <- asks fromDispatcher;
                                     tdch <- asks toDispatcher;
                                     emptyChan <- liftIO $ isEmptyChan fdch;
                                     (subsumed, newClauses) <- do if (null clauses || not emptyChan)
                                                                   then liftIO $ readChan fdch
                                                                   else return ([],[]);
                                                                            
                                     nclauses <- return (clauses ++ newClauses);
                                     liftIO $ print "nclaues";
                                     liftIO $ print nclauses;
                                     -- nclauses <- eliminarSubsumed(subsumed, nclauses);
                                     -- inUse    <- eliminarSubsumed(subsumed, inUse);
                                     new <- return ([]);
                                     (nclauses, nprocessed) <- workerInnerLoop 0 nclauses processed;
                                     liftIO $ print "Processed inner:";
                                     liftIO $ print (nclauses, nprocessed);
                                     if not (nprocessed == 0)
                                      then liftIO $ (writeChan tdch (nprocessed, []))
                                      else return ()
                                     workerLoopAux 0 nclauses
		

workerInnerLoop :: IsOrdering cmp => Int -> [FullClause cmp (At Nom Opaque)] -> Int -> Worker cmp ([FullClause cmp (At Nom Opaque)], Int)
workerInnerLoop iter clauses processed = do if (not (null clauses) && iter < 4)
                                                    then do given <- return (head clauses);
                                                            clauses <- return (tail clauses);
                                                            nprocessed <- return (processed + 1);
                                                            workerInnerLoop (iter +1) clauses nprocessed
                                                    else return (clauses, processed)
