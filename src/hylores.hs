module Main ( HyLoRes.Main.main )

where

import Prelude hiding ( catch )

import System.IO         ( hPrint, stderr )
import System.Exit       ( exitWith, ExitCode(ExitFailure) )
import Control.Exception ( catch )

import qualified HyLoRes.Main ( main )
import HyLoRes.Core.GivenClauseAlg ( Result(SAT, UNSAT, TIMEOUT) )

main :: IO ()
main = do r <- HyLoRes.Main.main
                `catch` \e -> do
                    hPrint stderr (show e)
                    exit r_RUNTIME_ERROR
          --
          case r of
            Nothing      -> exit r_DID_NOT_RUN
            Just (SAT _) -> exit r_SAT
            Just UNSAT   -> exit r_UNSAT
            Just TIMEOUT -> exit r_TIMEOUT
    --
    where r_SAT           = 1
          r_UNSAT         = 2
          r_TIMEOUT       = 3
          r_DID_NOT_RUN   = 10
          r_RUNTIME_ERROR = 13

exit :: Int -> IO a
exit = exitWith . ExitFailure

