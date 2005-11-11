----------------------------------------------------
--                                                --
-- OrderedTree.hs:                                --
-- Structure used for the Clause Repository.      --
-- Optimized for subsumption checking.            --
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

module OrderedTree (
   emptyCR, 
   OTree, 
   insertOTL, 
   setSubsCl, 
   unrollOT
)

where

import Base(qsortabs)
import FastClause(FastClause, fold')
import Fmap(IFormula)

data OTree = T Int [OTree]
	     deriving (Show, Eq)

{- myCompare: Compares two integers for their absolute value, and then sign -}
myCompare :: Int -> Int -> Ordering
myCompare a b = case (compare (abs a) (abs b)) 
		of {
		    GT -> GT;
		    LT -> LT;
		    EQ -> compare a b;
		    }

{- 
   emptyOTL: returns the empty list of Otrees.
-}

emptyCR :: [OTree]
emptyCR = []

{-
  This is a simple adaptor between the new FastClause representation and the
  old [Int] implementation. Should be rewritten for performance.
-}
insertOTL :: [OTree] -> FastClause -> [OTree]
insertOTL t c = insertOTL' t (asIFormulaList c)

asIFormulaList :: FastClause -> [IFormula]
asIFormulaList = qsortabs . (fold' (:) [])


{-
   insertOTL': Given

   - An Otree list 
   - A list of Integers (representing a clause)
  
  Returns the Otree obtained after inserting the list in the proper position.

  We use the following order:

  -1 -> -4  
   |
   1 -> -3 -> 4 -> 5 -> 6.
   | 
  -2 -> -5 -> -7
   |     \
  ...      7 -> -9

-}

insertOTL' :: [OTree] -> [IFormula] -> [OTree]

insertOTL' [] ns = [asOT ns]
insertOTL' (t:lt) [] = (t:lt)
insertOTL' (t@(T r _):lt) [n] =
    case (myCompare r n) 
	 of {
	     LT -> (t:insertOTL' lt [n]);
	     EQ -> ((T n []): lt);
             GT -> ((asOT [n]):t:lt);
	    }
insertOTL' (t@(T r ch):lt) (n: ns) =
     case (myCompare r n) 
	 of {
	     LT -> (t:insertOTL' lt (n:ns));
	     EQ ->(T r (insertOTL' ch ns):lt);
	     GT ->((asOT (n:ns)):t:lt);
	     }

{-
  asOT: Given

  - A list of integers (representing a clause)

  returns its representations as a (linear) OTree.
-}
asOT :: [Int] -> OTree

asOT [] =
    error ("Error in function OrderedTree.asOT: the parameter cannot be an empty list.")

asOT [n] = 
    T n []
asOT (n1:n2:ns) = 
    T n1 [asOT (n2:ns)]

{-
   unrollOT: Given

   - an OTree

   Retunrs the list of clauses (as lists of integers) represented by
   the OTree.
-}

unrollOT :: [OTree] -> [[Int]]

unrollOT tl = 
    foldr (++) [] (map unrollOTInt tl)

unrollOTInt :: OTree -> [[Int]]

unrollOTInt (T n []) = 
    [[n]]
unrollOTInt (T n (t:lt)) = 
    let
      ll = map unrollOTInt (t:lt);   -- [[[Int]]]
      conc = foldr (++) [] ll;  -- [[Int]]
      fin =  map (n:) conc;
    in fin



{-
  This is a simple adaptor between the new FastClause representation and the
  old [Int] implementation. Should be rewritten for performance.
-}
setSubsCl :: [OTree] -> FastClause -> Bool
setSubsCl t c = setSubsCl' t (asIFormulaList c)

{-
  setSubsCl': Given

   - a list of OTrees cr (representing the Clause repository)
   - a list of integers l (representing a clause)

   Returns true if a clause in cr subsumes l.
-}


{-# INLINE setSubsCl' #-}     
                                                                           
setSubsCl' :: [OTree] -> [Int] -> Bool

setSubsCl' [] (_:_) = 
    False
setSubsCl' _ [] = 
    False
setSubsCl' ((T r ch):ts) (n:ns) = 
    let { myEq = \x -> \y -> (myCompare x y) == EQ;
	  myGEq= \x -> \y -> ((myCompare x y) == EQ || (myCompare x y) == GT); 
	  myGT = \x -> \y -> (myCompare x y) == GT;
	  } in
    if (any (myEq r) (n:ns)) -- If the root of the tree is in the list
    then if (ch == [])    -- And that was the end of the branch
	 then True        -- Then the branch is a subset of the formula
	 else (setSubsCl' ch (dropWhile (myGEq r) ns)) || setSubsCl' ts (n:ns)
	 -- If the branch continues, check the branches for subsumption of
	 -- the elements of the list that are greater than the root
	 -- (the branches are ordered), and the rest of the trees
	 -- for the complete list, in case the branches return negative results
    else if (myGT r (last (n:ns))) -- All trees coming after this one won't have
         then False            -- elements in the list if the condition is true.
	 else setSubsCl' ts (n:ns) -- Check the rest of the trees if there is 
	                           -- still hope
	                           
