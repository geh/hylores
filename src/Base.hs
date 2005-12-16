----------------------------------------------------
--                                                --
-- Base.hs                                        --
-- General use functions                          --
--                                                --
----------------------------------------------------

{-
Copyright (C) HyLoRes 2002-2005
Carlos Areces     - areces@loria.fr      - http://www.loria.fr/~areces
Daniel Gorin      - dgorin@dc.uba.ar
Juan Heguiabehere - juanh@inf.unibz.it - http://www.inf.unibz.it/~juanh/

This program is free software; you can redistribute it and/or
modify it under the terms of the GNU General Public License
as published by the Free Software Foundation; either version 2
of the License, or (at your option) any later version.

This program is distributed in the hope that it will be useful,
but WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
GNU General Public License for more details.

You should have received a copy of the GNU General Public License
along with this program; if not, write to the Free Software
Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA  02111-1307,
USA.
-}

module Base

where

{- qsort: sorting algorithm with elimination of duplicates -}
qsort :: Ord a => [a] -> [a]
qsort []     = []
qsort (x:xs) = qsort elts_lt_x ++ [x] ++ qsort elts_gr_x
    where elts_lt_x = [y | y <- xs, y < x]
          elts_gr_x = [y | y <- xs, y > x]

qsortf :: (a -> a -> Ordering) -> [a] -> [a]
qsortf _   []    = []
qsortf cf (x:xs) = qsortf cf elts_lte_x ++ [x] ++ qsortf cf elts_gr_x
    where elts_lte_x  = [y | y <- xs, ((y `cf` x) == EQ) || ((y `cf` x )== LT)]
          elts_gr_x   = [y | y <- xs, (y `cf` x )== GT]


{- qsortabs:
   Orders a list of integers which does not contains repetitons
   by their absolute value
-}
qsortabs :: [Int] -> [Int]
qsortabs []     = []
qsortabs (x:xs) = qsortabs elts_lt_x ++ [x] ++ qsortabs elts_gr_x
    where elts_lt_x = [y | y <- xs, ((abs y) < (abs x))]
          elts_gr_x = [y | y <- xs, ((abs y) > (abs x))]


{- filterFirst:
   Removes the first (i.e. leftmost) occurrence that satisfies f
-}
filterFirst :: (a -> Bool) -> [a] -> [a]
filterFirst _  []    = []
filterFirst f (x:xs) = if f x then xs else (x:(filterFirst f xs))

{- partition: Given

  - a predicate p (a -> Bool)
  - l, a list of [a]

  returns a pair (l1, l2) such that l1 ++ l2 is a permutation of l
  and x appears in l1 iff p x is True
-}
partition :: (a -> Bool) -> [a] -> ([a], [a])
partition p [] = ([], [])
partition p (x:xs) = if p x then (x:posxs, negxs) else (posxs, x:negxs)
                  where (posxs, negxs) = partition p xs

compareUsing :: Ord b => (a -> b) -> a -> a -> Ordering
compareUsing f x y = compare (f x) (f y)

{- both: Given

  - a predicate p1
  - a predicate p2

  returns True iff both p1(x) and p2(x) return True
-}
both :: (a -> Bool) -> (a -> Bool) -> (a -> Bool)
both p1 p2 x = (p1 x) && (p2 x)

{- atLeastOne: Given

  - a predicate p1
  - a predicate p2
  - an element x

  returns True iff p1(x) or p2(x) return True
-}
atLeastOne :: (a -> Bool) -> (a -> Bool) -> (a -> Bool)
atLeastOne p1 p2 x = (p1 x) || (p2 x)


{- separate: Given

  - a separator s
  - a list l of some instance of Show

  returns a String with that "shows" all the elements of l,
  separating every contiguous elements with s
-}
separate :: Show a => String -> [a] -> String
separate _ []  = []
separate _ [x] = show x
separate s (x:xs) = (show x) ++ s ++ (separate s xs)


{- commaSeparate: Given

  - a list l of some instance of Show

  returns a String with all the elements of l separated by commas
-}
commaSeparate :: Show a => [a] -> String
commaSeparate l = separate ", " l

{- commaSeparateHdr: Given

  - a string which represents a header
  - a list l of some instance of Show

  returns a String with the header, followed by all the elements
  of l separated by commas, one below the other, and properly indented.
-}
commaSeparateHdr :: Show a => String -> [a] -> String
commaSeparateHdr hdr l = hdr ++ (separate separator l)
           where separator = ",\n" ++ indent
                 indent    = map (const ' ') hdr

{- printcommaSeparateHdr: Given

  - a string which represents a header
  - a list l of some instance of Show

  prints the header, followed by all the elements
  of l separated by commas, one below the other, and properly indented.
-}
printCommaSeparateHdr :: Show a => String -> [a] -> IO ()
printCommaSeparateHdr hdr l = do
                             let indent    = map (const ' ') hdr
                             let separator = ",\n" ++ indent
                             putStr hdr;
                             putStr (separate separator l)
