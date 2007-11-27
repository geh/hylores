module HyLoRes.Core.Subsumer (

    Channels(..),

    runSubsumer,

    MsgsFromDispatcher, MsgsToDispatcher, FromDispatcherData (..)
    
)

where

import Prelude hiding ( log )

import Control.Concurrent
import Control.Monad.State
import Control.Monad.Reader
import Control.Concurrent.Chan
import HyLoRes.Logger ( LoggerT, runLoggerT, LoggerCfg(..), log, LoggerEvent(..) )

import HyLoRes.ClauseSet.Subsumption.SubsumptionTrie ( SubsumptionTrie )
import qualified HyLoRes.ClauseSet.Subsumption.SubsumptionTrie as ST
import HyLoRes.Clause.FullClause  ( FullClause )
import HyLoRes.Formula     ( IsOrdering,
                             At, Nom, Opaque)


type MsgsFromDispatcher   cmp = Chan (FromDispatcherData cmp)
type MsgsToDispatcher     cmp = Chan ([FullClause cmp (At Nom Opaque)])
type MsgFromSubsumerChild cmp = Chan (SubsumptionResult cmp)

data SubsumptionResult cmp = SUBSUMED |CLAUSE (FullClause cmp (At Nom Opaque))  

data FromDispatcherData cmp = STOP | CLAUSES ([FullClause cmp (At Nom Opaque)])
data Channels cmp = CH{
    fromDispatcher :: MsgsFromDispatcher cmp,
    toDispatcher   :: MsgsToDispatcher cmp}


data SData cmp = SD{ checked  :: [FullClause cmp (At Nom Opaque)]}

type Subsumer cmp = ReaderT (Channels cmp) (LoggerT (StateT SubsumptionTrie ( StateT (SData cmp) IO)))

type SubsumerChild cmp = ReaderT (MsgFromSubsumerChild cmp) (StateT SubsumptionTrie (IO))

emptySD :: SData cmp
emptySD = SD{checked = []}

runSubsumer :: IsOrdering cmp => Channels cmp  -> LoggerCfg -> SubsumptionTrie -> IO ()
runSubsumer chs lc tr =  (`evalStateT` emptySD)
                         . (`evalStateT` tr)
                         . (`runLoggerT` ("[S]: ", lc))
                         . (`runReaderT` chs) $ subsumerLoop

runSubsumerChild :: IsOrdering cmp => MsgFromSubsumerChild cmp -> SubsumptionTrie -> FullClause cmp (At Nom Opaque) -> IO ()
runSubsumerChild fs tr cl = (`evalStateT` tr)
                             . (`runReaderT` fs) $ subsumes cl


subsumes :: FullClause cmp (At Nom Opaque) -> SubsumerChild cmp ()
subsumes cl = do fc <- ask
                 tr <- lift get
                 if ST.subsumes tr cl
                    then liftIO $ writeChan fc SUBSUMED
                    else liftIO $ writeChan fc (CLAUSE cl)

subsumerLoop :: IsOrdering cmp => Subsumer cmp ()
subsumerLoop = do 
                  chans <- channels
                  m <- liftIO $ readChan (fromDispatcher chans)
                  case m   of
                         (STOP) ->
                           do return ()
                         (CLAUSES cls) ->
                           do 
                              let toCheck = length cls                       
                              log L_Comm $ concat ["Clauses from Dispatcher: ", show toCheck]
                              (_, notSubsumed) <- return $ execState(mapM_ checkLocalSubsumption cls) (ST.empty, [])

                              fc <- liftIO $ newChan
                              tr <- trie
                              forM_ (notSubsumed) $ \cl -> do
                                  liftIO $ (forkIO $ runSubsumerChild fc tr cl)
                              forM_ (notSubsumed) $ \_ -> do
                                   msg <- liftIO $ readChan fc
                                   case msg of
                                        (CLAUSE cl) ->
                                            do addToTrie cl
                                        _ ->
                                            do return ()
            
                              sd' <- sdata
                              let subsumed = toCheck - (length $ checked sd')
                              liftIO $ writeChan (toDispatcher chans)  (checked sd')
                              log L_Comm $ concat ["Checked : ", show (checked sd')]
                              log L_Comm $ concat ["Subsumed : ", show subsumed]
                              lift . lift . lift $ put sd'{checked=[]}
                              subsumerLoop

checkLocalSubsumption :: IsOrdering cmp => FullClause cmp (At Nom Opaque) -> State (SubsumptionTrie, [FullClause cmp (At Nom Opaque)]) ()
checkLocalSubsumption cl = do (st, cls) <- get
                              if not (ST.subsumes st cl) 
                               then put $ (ST.add cl st, cl : cls)
                               else put $ (st, cls)
addToTrie :: IsOrdering cmp => FullClause cmp (At Nom Opaque) -> Subsumer cmp ()
addToTrie cl = do sd <- sdata
                  lift . lift . lift $ put sd{checked = cl : (checked sd)} 
                  st <- trie
                  lift . lift $ put (ST.add cl st)

channels :: Subsumer cmp (Channels cmp)
channels = ask

trie :: Subsumer cmp (SubsumptionTrie)
trie = ( lift . lift ) $ get

sdata :: Subsumer cmp (SData cmp)
sdata = ( lift . lift . lift) $ get

