module HyLoRes.Core.Subsumer (

    Channels(..),

    runSubsumer
    
)

where

import Control.Monad.State
import Control.Monad.Reader
import Control.Concurrent.Chan
import Data.Maybe ( catMaybes )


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

type Subsumer cmp = ReaderT (Channels cmp) (StateT SubsumptionTrie IO)

runSubsumer :: IsOrdering cmp => Channels cmp -> SubsumptionTrie -> IO ()
runSubsumer chs trie =  (`evalStateT` trie)
                        . (`runReaderT` chs) $ subsumerLoop


subsumes :: FullClause cmp f -> Subsumer cmp Bool
subsumes cl = do 
                 st <- get
                 return (ST.subsumes st cl)

subsumerLoop :: IsOrdering cmp => Subsumer cmp ()
subsumerLoop = do 
                  chans <- channels
                  cls <- liftIO $ readChan (fromDispatcher chans)
                  subsumed <- sequence (map checkSubsumption cls)
                  liftIO $ writeChan (toDispatcher chans)  (catMaybes subsumed)
                  subsumerLoop
 
checkSubsumption :: IsOrdering cmp
                 => FullClause cmp (At Nom Opaque)
                 -> Subsumer cmp (Maybe (FullClause cmp (At Nom Opaque)))
checkSubsumption fullCl = 
    do
        wasSubsumed    <- subsumes fullCl
        if wasSubsumed
          then return . Just $ fullCl
          else do
                  st <- get
                  put (ST.add fullCl st)
                  return Nothing


channels :: Subsumer cmp (Channels cmp)
channels = ask



