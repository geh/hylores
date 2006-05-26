module Classify(Classification, classifyBy,
                classifyListBy, classifySetBy,
                criteria2, criteria3)

where

import Data.List(foldl')

import Data.Map(Map)
import qualified Data.Map as Map(empty, insertWith)

import Data.Set(Set)
import qualified Data.Set as Set(toList)

type Classification k v = Map k [v]

classifyBy :: Ord k => (v -> k) -> v -> Classification k v -> Classification k v
classifyBy criteria x = Map.insertWith (const (x:)) (criteria x) [x]

classifyListBy :: Ord k => (v -> k) -> [v] -> Classification k v
classifyListBy criteria = foldl' (flip $ classifyBy criteria) Map.empty

classifySetBy :: Ord k => (v -> k) -> Set v -> Classification k v
classifySetBy criteria = classifyListBy criteria . Set.toList

criteria2 :: (a -> b) -> (a -> c) -> a -> (b, c)
criteria2 f1 f2 x = (f1 x, f2 x)

criteria3 :: (a -> b) -> (a -> c) -> (a -> d) -> a -> (b, c, d)
criteria3 f1 f2 f3 x = (f1 x, f2 x, f3 x)