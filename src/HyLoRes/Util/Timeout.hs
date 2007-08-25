{-# OPTIONS_GHC -fglasgow-exts #-}
module HyLoRes.Util.Timeout(timeout) where


import Control.Exception  ( Exception(DynException), throwDyn, catchDyn,
                           block, unblock )
import Control.Concurrent ( threadDelay, throwTo, myThreadId,
                            forkIO, killThread )

import Data.Dynamic ( Typeable, toDyn )
import Data.Unique  ( Unique, newUnique )


data TimeOut = TimeOut Unique deriving Typeable

timeout :: Integer -> IO a -> IO a -> IO a
timeout secs action on_timeout =
    let {
     timeout_thread seconds parent i =
     do {
         threadDelay ((fromInteger seconds) * 1000000);
         throwTo parent (DynException (toDyn (TimeOut i)))
        }
    } in
   do {
       parent  <- myThreadId;
       i       <- newUnique;
       block (do
          timeoutThreadId <- forkIO (timeout_thread secs parent i);
          Control.Exception.catchDyn
            ( unblock (
                do {
                   result <- action;
                   killThread timeoutThreadId;
                   return result;
                   }
              )
            )
            ( \exception ->
                case exception of
                    TimeOut u | u == i -> unblock on_timeout
                    _ -> do {
                                killThread timeoutThreadId;
                                throwDyn exception
                                }
            )
         )
       }
