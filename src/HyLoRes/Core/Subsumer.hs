module HyLoRes.Core.Subsumer (

    Channels(..),

    runSubsumer,

    MsgsFromDispatcher, MsgsToDispatcher
    
)

where

import Prelude hiding ( log )

import Control.Monad.State
import Control.Monad.Reader
import Control.Concurrent.Chan
import HyLoRes.Logger ( LoggerT, runLoggerT, LoggerCfg, log, LoggerEvent(..) )

import HyLoRes.ClauseSet.Subsumption.SubsumptionTrie ( SubsumptionTrie )
import qualified HyLoRes.ClauseSet.Subsumption.SubsumptionTrie as ST
import HyLoRes.Clause.FullClause  ( FullClause )
import HyLoRes.Formula     ( IsOrdering,
                             At, Nom, Opaque)


type MsgsFromDispatcher cmp = Chan ([FullClause cmp (At Nom Opaque)])
type MsgsToDispatcher   cmp = Chan ([FullClause cmp (At Nom Opaque)])

data Channels cmp = CH{
    fromDispatcher :: MsgsFromDispatcher cmp,
    toDispatcher   :: MsgsToDispatcher cmp}

data SData cmp = SD{ checked  :: [FullClause cmp (At Nom Opaque)]}

type Subsumer cmp = ReaderT (Channels cmp) (LoggerT (StateT SubsumptionTrie ( StateT (SData cmp) IO)))

emptySD :: SData cmp
emptySD = SD{checked = []}

runSubsumer :: IsOrdering cmp => Channels cmp  -> LoggerCfg -> SubsumptionTrie -> IO ()
runSubsumer chs lc tr =  (`evalStateT` emptySD)
                         . (`evalStateT` tr)
                         . (`runLoggerT` ("[S]: ", lc))
                         . (`runReaderT` chs) $ subsumerLoop


subsumes :: FullClause cmp f -> Subsumer cmp Bool
subsumes cl = do 
                 st <- trie
                 return (ST.subsumes st cl)

subsumerLoop :: IsOrdering cmp => Subsumer cmp ()
subsumerLoop = do 
                  chans <- channels
                  cls <- liftIO $ readChan (fromDispatcher chans)
                  log L_Comm $ concat ["Clauses from Dispatcher: ", show (length cls)]
                  forM (cls) $ \i -> do
                                        sd <- sdata
                                        wasSubsumed <- subsumes i
                                        if wasSubsumed
                                         then  do log L_Comm $ concat ["Subsumed: ", show (i)]
                                         else do lift . lift . lift $ put sd{checked = i : (checked sd)} 
                                                 st <- trie
                                                 lift . lift $ put (ST.add i st)
                                                

                  sd' <- sdata
                  liftIO $ writeChan (toDispatcher chans)  (checked sd')
                  log L_Comm $ concat ["Checked : ", show (checked sd')]
                  lift . lift . lift $ put sd'{checked=[]}
                  subsumerLoop
 


channels :: Subsumer cmp (Channels cmp)
channels = ask

trie :: Subsumer cmp (SubsumptionTrie)
trie = ( lift . lift ) $ get

sdata :: Subsumer cmp (SData cmp)
sdata = ( lift . lift . lift) $ get
