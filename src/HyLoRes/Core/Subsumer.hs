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
import HyLoRes.Logger ( LoggerT, runLoggerT, LoggerCfg(..),
                        log, LoggerEvent(..) )

import HyLoRes.ClauseSet.Subsumption.SubsumptionTrie ( SubsumptionTrie )
import qualified HyLoRes.ClauseSet.Subsumption.SubsumptionTrie as ST

import HyLoRes.Clause.FullClause  ( FullClause )

import HyLoRes.Formula ( At, Nom, Opaque )


type MsgsFromDispatcher   = Chan FromDispatcherData
type MsgsToDispatcher     = Chan [FullClause (At Nom Opaque)]
type MsgFromSubsumerChild = Chan SubsumptionResult

data SubsumptionResult = SUBSUMED
                       | CLAUSE (FullClause (At Nom Opaque))

data FromDispatcherData = STOP
                        | CLAUSES [FullClause (At Nom Opaque)]

data Channels = CH{fromDispatcher :: MsgsFromDispatcher,
                   toDispatcher   :: MsgsToDispatcher}


data SData = SD{ checked  :: [FullClause (At Nom Opaque)] }

type Subsumer = ReaderT Channels       (
                LoggerT                (
                StateT SubsumptionTrie (
                StateT SData
                IO)))

type SubsumerChild = ReaderT MsgFromSubsumerChild (StateT SubsumptionTrie IO)

emptySD :: SData
emptySD = SD{checked = []}

runSubsumer :: Channels -> LoggerCfg -> SubsumptionTrie -> IO ()
runSubsumer chs lc tr =  (`evalStateT` emptySD)
                         . (`evalStateT` tr)
                         . (`runLoggerT` ("[S]: ", lc))
                         . (`runReaderT` chs) $ subsumerLoop

runSubsumerChild :: MsgFromSubsumerChild
                 -> SubsumptionTrie
                 -> FullClause (At Nom Opaque)
                 -> IO ()
runSubsumerChild fs tr cl = (`evalStateT` tr)
                             . (`runReaderT` fs) $ subsumes cl


subsumes :: FullClause (At Nom Opaque) -> SubsumerChild ()
subsumes cl = do fc <- ask
                 tr <- lift get
                 if ST.subsumes tr cl
                    then liftIO $ writeChan fc SUBSUMED
                    else liftIO $ writeChan fc (CLAUSE cl)

subsumerLoop :: Subsumer ()
subsumerLoop =
  do chans <- channels
     m <- liftIO $ readChan (fromDispatcher chans)
     case m of
       STOP        -> return ()
       CLAUSES cls ->
         do let toCheck = length cls
            log L_Comm $ concat ["Clauses from Dispatcher: ", show toCheck]
            let (_,notSubsumed) = execState (mapM_ checkLocalSubsumption cls)
                                            (ST.empty, [])
            --
            fc <- liftIO $ newChan
            tr <- trie
            forM_ notSubsumed $ \cl -> do
              liftIO $ (forkIO $ runSubsumerChild fc tr cl)
            forM_ notSubsumed $ \_ -> do
              msg <- liftIO $ readChan fc
              case msg of
                CLAUSE cl' -> addToTrie cl'
                _         -> return ()
            --
            sd' <- sdata
            let subsumed = toCheck - (length $ checked sd')
            liftIO $ writeChan (toDispatcher chans)  (checked sd')
            log L_Comm $ concat ["Checked : ", show (checked sd')]
            log L_Comm $ concat ["Subsumed : ", show subsumed]
            lift . lift . lift $ put sd'{checked=[]}
            subsumerLoop

checkLocalSubsumption :: FullClause (At Nom Opaque)
                      -> State (SubsumptionTrie,[FullClause (At Nom Opaque)]) ()
checkLocalSubsumption cl = do (st, cls) <- get
                              if not (ST.subsumes st cl)
                               then put $ (ST.add cl st, cl : cls)
                               else put $ (st, cls)

addToTrie :: FullClause (At Nom Opaque) -> Subsumer ()
addToTrie cl = do sd <- sdata
                  lift . lift . lift $ put sd{checked = cl : (checked sd)}
                  st <- trie
                  lift . lift $ put (ST.add cl st)

channels :: Subsumer Channels
channels = ask

trie :: Subsumer SubsumptionTrie
trie = lift . lift $ get

sdata :: Subsumer SData
sdata = lift . lift . lift $ get
