module HyLoRes.Config ( Params(..) )

where

data Params = P{
               mustLogState  :: Bool,   -- Log clause set during computing?
               mustLogRules  :: Bool,   -- Log Rules during computing?
               clausesOrd    :: String, -- Ordering criteria for Clauses
               timeoutVal    :: Int,    -- Timeout in seconds
               actModal      :: Bool,   -- Modal Formulas in Input?
               actHybr       :: Bool    -- Hybrid Formulas in Input?
              }