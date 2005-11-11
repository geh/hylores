----------------------------------------------------
--                                                --
-- HyLoLex.hs:                                    --
-- Hybrid Logic Syntax, lexer file.               --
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

module HyLoLex

where

import Prelude
import Char
import Base

type PosToken = (Token, Int, Int)

data Token = 
    TokenBegin       | TokenEnd        | 
    TokenAt          | TokenAt2        | TokenDown       |
    TokenImp         | TokenDimp       |
    TokenNeg         | TokenAnd        | TokenOr         |
    TokenProp String | TokenNom String | TokenVar String |
    TokenTrue        | TokenFalse      |
    TokenBox String  | TokenDia String |
    TokenSC          | TokenOB         | TokenCB |
    TokenUBox | TokenUDia

lexer :: Int -> Int -> [Char] -> [PosToken]
lexer l c []
    = []
lexer l c ('<':'-':'>':cs)
    = (TokenDimp, l, c): lexer l (c+3) cs
lexer l c ('-':'>':cs)
    = (TokenImp, l, c) : lexer l (c+2) cs
lexer l c ('d':'i':'a':cs) 
    = ((TokenDia "1"), l, c) : lexer l (c+3) cs
lexer l c ('<':cs) 
    = lexIsDia l (c+1) cs 
lexer l c ('b':'o':'x':cs) 
    = ((TokenBox "1"), l, c) : lexer l (c+3) cs
lexer l c('[':cs) 
    = lexIsBox l (c+1) cs 
lexer l c ('d':'o':'w':'n':cs)
    = ((TokenDown), l, c) : lexer l (c+4) cs
lexer l c (ch:cs) 
    | ch == 'A' = (TokenUBox, l, c) : lexer l (c+1) cs
    | ch == 'E' = (TokenUDia, l, c) : lexer l (c+1) cs
    | ch == '(' = (TokenOB, l, c) : lexer l (c+1) cs
    | ch == ')' = (TokenCB, l, c) : lexer l (c+1) cs
    | ((ch == '|') || (ch == 'v')) = (TokenOr, l, c) : lexer l (c+1) cs 
    | ((ch == '&') || (ch == '^')) = (TokenAnd, l, c) : lexer l (c+1) cs 
    | ((ch == '!') || (ch == '-') || (ch == '~')) = (TokenNeg, l, c): lexer l (c+1) cs 
    | ch == ';' = (TokenSC, l, c): lexer l (c+1) cs 
    | ch == ':' = (TokenAt, l, c): lexer l (c+1) cs 
    | ch == '@' = (TokenAt2, l, c): lexer l (c+1) cs
    | ((ch == '\r') || (ch == '\f') || (ch == '\v') || (ch == '\n')) = lexer (l+1) 1 cs
    | ((ch == ' ') || (ch == '\t')) = lexer l (c+1) cs
    | isAlpha ch = lexName l (c+1) (ch:cs)
    | ch == (chr 123) = lexComment l (c+1) cs 0
    | otherwise = error ("Syntax error near line " ++ 
				   show l ++ 
				   ", col. " ++
				   show c)

lexComment :: Int -> Int -> [Char] -> Int -> [PosToken]
lexComment l c (ch:cs) n 
    | ch == (chr 125) = if (n <= 0)  then lexer l (c+1) cs else lexComment l (c+1) cs (n-1)
    | ch == (chr 123) = lexComment l (c+1) cs (n+1)
    | (ch == '\r') || (ch == '\f') || (ch == '\v') || (ch == '\n') = lexComment (l+1) 1 cs n
    | otherwise      = lexComment l (c+1) cs n 

lexIsBox :: Int -> Int -> [Char] -> [PosToken]
lexIsBox l c cs = 
    case break (==']') cs of
       ([],h:rest) -> ((TokenBox "1"), l, c) : lexer l (c+1) rest
       (rel, h:rest) -> 
           case upRel rel of
		Just num -> ((TokenBox num), l, c) : lexer l (c+1+(length rel)) rest 

lexIsDia :: Int -> Int -> [Char] -> [PosToken]
lexIsDia l c cs = 
    case break (=='>') cs of
       ([],h:rest) -> ((TokenDia "1"), l, c) : lexer l (c+1) rest
       (rel, h:rest) -> 
	   case upRel rel of
	        Just num -> ((TokenDia num), l, c) : lexer l (c+1+(length rel)) rest 


upRel :: [Char] -> Maybe [Char]
upRel (' ':rel) = 
    upRel rel
upRel ('R':rel) = 
    let {
	 (num, res) = span isDigit rel;
	} in 
    if ((not (num == [])) && (all isSpace res)) 
    then Just num
    else Nothing

upRel ('r':rel) = 
    let {
	 (num, res) = span isDigit rel
	} in
    if (not (num == [])) && (all isSpace res) 
    then Just num
    else Nothing
	     
lexName :: Int -> Int -> [Char] -> [PosToken]

lexName l c cs =
   case span isAlphaDigit cs of
      ("begin",rest) -> (TokenBegin, l, c) : lexer l (c+5) rest
      ("end",rest)   -> (TokenEnd, l, c) : lexer l (c+3) rest
      ("true",rest)  -> (TokenTrue, l, c) : lexer l (c+4) rest
      ("false",rest) -> (TokenNeg, l, c): (TokenTrue, l, c) : lexer l (c+5) rest
      (name,rest)    -> ((lexSortout name), l, c) : lexer l (c+ (length name)) rest
    where isAlphaDigit c = isAlpha c || isDigit c || c == '-'

lexSortout :: [Char] -> Token

lexSortout ('P':cs) = TokenProp cs
lexSortout ('p':cs) = TokenProp cs
lexSortout ('N':cs) = TokenNom cs
lexSortout ('n':cs) = TokenNom cs
lexSortout ('X':cs) = TokenVar cs
lexSortout ('x':cs) = TokenVar cs
