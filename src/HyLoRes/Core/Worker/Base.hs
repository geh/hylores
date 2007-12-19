module HyLoRes.Core.Worker.Base

where

import HyLoRes.ModelGen  ( HerbrandModel )

data Result = SAT HerbrandModel | UNSAT | TIMEOUT
