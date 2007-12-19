{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Core.SMP.Base (
    WorkerId,
    --
    ChWorkerToMain,
    ChDispatcherToMain,
    --
    ChWorkerToDispatcher,   MsgWorkerToDispatcher(..),
    ChDispatcherToWorker,   MsgDispatcherToWorker(..),
    --
    ChSubsumerToDispatcher, MsgSubsumerToDispatcher,
    ChDispatcherToSubsumer, MsgDispatcherToSubsumer(..)
)

where

import Control.Concurrent.Chan ( Chan )

import HyLoRes.Formula ( At, Nom, Opaque )

import Data.Array ( Ix )

import HyLoRes.Clause.BasicClause ( BasicClause )
import HyLoRes.Clause.FullClause  ( FullClause )

import HyLoRes.Core.Worker.Base ( Result )

newtype WorkerId = W Int deriving (Read, Show, Eq, Ord, Enum, Ix,Num)

type ChWorkerToMain         = Chan Result
type ChDispatcherToMain     = Chan Result

type ChWorkerToDispatcher   = Chan MsgWorkerToDispatcher
type ChDispatcherToWorker   = Chan MsgDispatcherToWorker

type ChSubsumerToDispatcher = Chan MsgSubsumerToDispatcher
type ChDispatcherToSubsumer = Chan MsgDispatcherToSubsumer

data MsgDispatcherToWorker   = GET_INUSE
                             | D2W_CLAUSES [FullClause (At Nom Opaque)]

data MsgWorkerToDispatcher   = NEW Int [BasicClause]
                             | INUSE [FullClause (At Nom Opaque)]

type MsgSubsumerToDispatcher = [FullClause (At Nom Opaque)]

data MsgDispatcherToSubsumer = STOP
                             | D2S_CLAUSES [FullClause (At Nom Opaque)]
