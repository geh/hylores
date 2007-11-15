module HyLoRes.Core.Subsumer (

    Channels(..),

    runSubsumer,

    MsgsFromDispatcher, MsgsToDispatcher
    
)

where

import Prelude hiding ( log )

import Control.Concurrent
import Control.Monad.State
import Control.Monad.Reader
import Control.Concurrent.Chan
import HyLoRes.Logger ( LoggerT, runLoggerT, LoggerCfg, log, LoggerEvent(..) )

import HyLoRes.ClauseSet.Subsumption.SubsumptionTrie ( SubsumptionTrie )
import qualified HyLoRes.ClauseSet.Subsumption.SubsumptionTrie as ST
import HyLoRes.Clause.FullClause  ( FullClause )
import HyLoRes.Formula     ( IsOrdering,
                             At, Nom, Opaque)


type MsgsFromDispatcher   cmp = Chan ([FullClause cmp (At Nom Opaque)])
type MsgsToDispatcher     cmp = Chan ([FullClause cmp (At Nom Opaque)])
type MsgToSubsumerChild   cmp = Chan (FullClause cmp (At Nom Opaque))
type MsgFromSubsumerChild cmp = Chan (SubsumptionResult cmp)

data SubsumptionResult cmp = SUBSUMED |CLAUSE (FullClause cmp (At Nom Opaque))  

data Channels cmp = CH{
    fromDispatcher :: MsgsFromDispatcher cmp,
    toDispatcher   :: MsgsToDispatcher cmp}

data ChildChannels cmp = CCH{
    toChild :: MsgToSubsumerChild cmp,
    fromChild   :: MsgFromSubsumerChild cmp}

data SData cmp = SD{ checked  :: [FullClause cmp (At Nom Opaque)]}

type Subsumer cmp = ReaderT (Channels cmp) (LoggerT (StateT SubsumptionTrie ( StateT (SData cmp) IO)))

type SubsumerChild cmp = ReaderT (ChildChannels cmp) (StateT SubsumptionTrie (IO))

emptySD :: SData cmp
emptySD = SD{checked = []}

runSubsumer :: IsOrdering cmp => Channels cmp  -> LoggerCfg -> SubsumptionTrie -> IO ()
runSubsumer chs lc tr =  (`evalStateT` emptySD)
                         . (`evalStateT` tr)
                         . (`runLoggerT` ("[S]: ", lc))
                         . (`runReaderT` chs) $ subsumerLoop

runSubsumerChild :: IsOrdering cmp => ChildChannels cmp -> SubsumptionTrie -> IO ()
runSubsumerChild chs tr =  (`evalStateT` tr)
                         . (`runReaderT` chs) $ subsumes


subsumes :: SubsumerChild cmp ()
subsumes = do chans <- ask
              let tc = toChild chans
              let fc = fromChild chans
              tr <- lift get
              cl <- liftIO $ readChan tc
              if ST.subsumes tr cl
                 then liftIO $ writeChan fc SUBSUMED
                 else liftIO $ writeChan fc (CLAUSE cl)

subsumerLoop :: IsOrdering cmp => Subsumer cmp ()
subsumerLoop = do 
                  chans <- channels
                  cls <- liftIO $ readChan (fromDispatcher chans)
                  log L_Comm $ concat ["Clauses from Dispatcher: ", show (length cls)]
                  (_, notSubsumed) <- return $ execState(mapM_ checkLocalSubsumption cls) (ST.empty, [])

                  tc <- liftIO $ newChan
                  fc <- liftIO $ newChan
                  let cch = CCH {toChild = tc,
                                 fromChild = fc}
                  tr <- trie
                  forM_ (notSubsumed) $ \cl -> do
                      liftIO $ writeChan tc cl                                              
                      liftIO $ (forkIO $ runSubsumerChild cch tr)
                  forM_ (notSubsumed) $ \_ -> do
                       msg <- liftIO $ readChan fc
                       case msg of
                            (CLAUSE cl) ->
                                do addToTrie cl
                            _ ->
                                do return ()

                  sd' <- sdata
                  liftIO $ writeChan (toDispatcher chans)  (checked sd')
                  log L_Comm $ concat ["Checked : ", show (checked sd')]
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
