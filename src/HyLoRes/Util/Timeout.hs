{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Util.Timeout( withNoTimeout, notifyOnTimeout ) where

import Control.Concurrent      ( forkIO, threadDelay )
import Control.Concurrent.MVar ( MVar, newEmptyMVar, putMVar )

notifyOnTimeout :: Int -> (MVar () -> IO a) -> IO a
notifyOnTimeout secs action = do timeout_signal <- newEmptyMVar
                                 forkIO $ watchdog_thread timeout_signal
                                 action timeout_signal
    --
    where watchdog_thread mv = do threadDelay (secs * 1000000)
                                  putMVar mv ()

withNoTimeout :: (MVar () -> IO a) -> IO a
withNoTimeout = (newEmptyMVar >>=)