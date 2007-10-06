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
                             At, Nom, Opaque, symbol, label, level, nomId )
import HyLoRes.Formula.Rep ( insertInRep , FormRep)
import HyLoRes.Formula.NF  ( fromNF )
import qualified HyLoRes.Formula.Rep as FR

import HyLoRes.Util.Classify ( classifyListBy )

import HyLoRes.Core.Worker ( Result(..) )
import HyLoRes.ModelGen ( buildHerbrandModel )

type MsgsToMain         cmp = Chan (Result cmp)
type MsgsToWorker       cmp = Chan ([FullClause cmp (At Nom Opaque)], [FullClause cmp (At Nom Opaque)])
type MsgsFromWorker     cmp = Chan (Int, [BasicClause cmp])
type WorkerCount            = Int

data DispatcherChans cmp = DC{dtoMain     :: MsgsToMain cmp,
                              toWorkers   :: Array Int (MsgsToWorker cmp),
                              fromWorkers :: MsgsFromWorker cmp}

type Dispatcher cmp = ReaderT (DispatcherChans cmp) (
                      ReaderT WorkerCount (
                      StateT  [BasicClause cmp] (
                      StateT  ClauseId (
                      StateT  (FormRep  cmp)
                      IO))))


hash :: NomSymbol cmp -> Int
hash nom  = maybe (level nom) fromIntegral (nomId nom)


dispatcherLoop :: IsOrdering cmp => SelFunc cmp -> Dispatcher cmp ()
dispatcherLoop sf = do loopAux sf 0
                       mch <- asks dtoMain;                       
                       liftIO $ writeChan mch (SAT (buildHerbrandModel [] newSet ));

loopAux :: IsOrdering cmp => SelFunc cmp -> Int -> Dispatcher cmp ()
loopAux sf counter = do distribuirClausulas sf
                        new <- newClauses
                        counter' <- return (counter + (length $ new));
                        (processed, new') <- leerMensajesWorkers;
                        putNew new';
                        counter'' <- return (counter' - processed);
                        if ((counter'' == 0)  && (null new'))
                         then return ()
                         else loopAux sf counter''


distribuirClausulas :: IsOrdering cmp => SelFunc cmp -> Dispatcher cmp ()
distribuirClausulas sf =
    do
        new <- newClauses
        fullCls <- mapM (mkFullClause sf) new
        n <- workerCount
        let cf = classifyListBy ((`mod` n) . hash . symbol . label .
                                 distFormula) fullCls
        mapM_ (w []) (Map.toList cf)


w ::  IsOrdering cmp => [FullClause cmp (At Nom Opaque)]
                        -> (Int , [FullClause cmp (At Nom Opaque)])
                        -> Dispatcher cmp ()
w subsumed (n,clauses)  =
    do {
        workers <- asks toWorkers;
        liftIO $ writeChan
                  (workers ! n) (subsumed, clauses);
       }


--mkFullClauses :: IsOrdering cmp => SelFunc cmp -> [BasicClause cmp] -> Dispatcher cmp ([FullClause cmp (At Nom Opaque)])
--mkFullClauses sf cls = do 
--                          newClauseId <- nextClauseId
--                          return (map (makeFullClause fr sf (nextClauseId >> return ()) cls))
--    where fr        = execState (mapM_ (modify . flip insertInRep . fromNF) all_forms) emptyFR
--          all_forms = concatMap toFormulaList cls

mkFullClause :: IsOrdering cmp => SelFunc cmp -> BasicClause cmp -> Dispatcher cmp (FullClause cmp (At Nom Opaque))
mkFullClause sf cl = do 
                          incClauseId
                          newClauseId <- nextClauseId
                          let cl' = mergeAllDiamonds cl
                          let fs =  map fromNF (toAscFormulaList cl')
                          fr <- formRep
                          let fr' = foldl' FR.insertInRep fr fs
                          putFormRep fr'
                          return (makeFullClause fr' sf newClauseId cl)

leerMensajesWorkers ::  IsOrdering cmp => Dispatcher cmp (Int, [BasicClause cmp])
leerMensajesWorkers = do 
                        workerChan <- asks fromWorkers
                        (p, n) <- leerWorker (workerChan)                        
                        return (p,n)

leerWorker :: MsgsFromWorker cmp -> Dispatcher cmp (Int, [BasicClause cmp])
leerWorker chan = do {
                      liftIO $ readChan chan
                    }

{- nextClauseId:
  returns the next clause Id from the Dispatcher -}
nextClauseId :: Dispatcher cmp ClauseId
nextClauseId =  (lift. lift . lift) $ get

incClauseId :: Dispatcher cmp ()
incClauseId = (lift . lift . lift) $ modify (+ 1)

workerCount :: Dispatcher cmp WorkerCount
workerCount =  lift ask

formRep :: Dispatcher cmp (FormRep cmp)
formRep =  (lift . lift . lift . lift) $ get

putFormRep :: FormRep cmp -> Dispatcher cmp ()
putFormRep = lift . lift . lift . lift . put

newClauses :: Dispatcher cmp [BasicClause cmp]
newClauses = (lift . lift) $ get

putNew :: [BasicClause cmp] -> Dispatcher cmp ()
putNew = lift . lift . put
