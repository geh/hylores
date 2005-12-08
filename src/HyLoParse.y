----------------------------------------------------
--                                                --
-- HyLoParse.y:                                   -- 
-- Hybrid Logic Syntax, parser file for Happy     --
--                                                --
----------------------------------------------------

{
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

module HyLoParse
 
where 

import HyLoLexer(HyLoToken(..), FilePos, line, col)

import Formula
import SimpleClause(singletonClause)
}
  
%name parse
%tokentype { (HyLoToken, FilePos) }

%token 
             begin           { (TokenBegin    , _) }
             end             { (TokenEnd      , _) }
             at              { (TokenAt       , _) } 
             at2             { (TokenAt2      , _) } 
             down            { (TokenDown     , _) }
             prop            { (TokenProp $$  , _) }
             nom             { (TokenNom $$   , _) }
             var             { (TokenVar $$   , _) }
             true            { (TokenTrue     , _) }
             false           { (TokenFalse    , _) }
             neg             { (TokenNeg      , _) }
             and             { (TokenAnd      , _) }
             or              { (TokenOr       , _) }
             dimp            { (TokenDimp     , _) }
             imp             { (TokenImp      , _) }
             box             { (TokenBox $$   , _) }
             boxinv          { (TokenBoxInv $$, _) }
             dia             { (TokenDia $$   , _) }
             diainv          { (TokenDiaInv $$, _) }
             '('             { (TokenOB       , _) }
             ')'             { (TokenCB       , _) }
             ';'             { (TokenSC       , _) }
%right imp
%right dimp
%left or
%left and
%left box dia neg

%%

Input : 
  begin Formulas end               { $2 } 

Formula : 
  dia Formula      
{let (f,l) = $2 in (diamond (read $1) f, 'm':l)}

| diainv Formula      
{let (f,l) = $2 in (diamondInv (read $1) f, 'm':l)}

| box Formula      
{let (f,l) = $2 in (box (read $1) f, 'm':l)}

| boxinv Formula      
{let (f,l) = $2 in (boxInv (read $1) f, 'm':l)}

| Formula dimp Formula     
{let {
    (f1,l1) = $1;
    (f2,l2) = $3;
} in (conj (disj (neg f1) f2) (disj (neg f2) f1), l1++l2)}

| Formula imp Formula      
{ let {
    (f1,l1) = $1;
    (f2,l2) = $3;
} in (disj (neg f1) f2, l1++l2)}

| neg Formula              
{ let (f,l) = $2 in (neg f, l) } 

| Formula and Formula      
{ let {
    (f1,l1) = $1;
    (f2,l2) = $3;
} in (conj f1 f2, l1++l2)}

| Formula or Formula       
{ let {
    (f1,l1) = $1;
    (f2,l2) = $3;
} in (disj f1 f2, l1++l2)}

| nom at Formula           
{ let (f,l) = $3 in (at (inputNom (read $1)) f, ('h':l)) } 

| at2 nom Formula          
{ let (f,l) = $3 in (at (inputNom (read $2)) f, ('h':l)) } 

| var at Formula           
{ let (f,l) = $3 in (atv (read $1) f, ('h':l)) } 

| at2 var Formula          
{ let (f,l) = $3 in (atv (read $2) f, ('h':l)) } 

| down '(' var  Formula ')'
{ let (f,l) = $4 in (down (read $3) f, ('d':'h':l)) }

| nom                      
{ (nom (inputNom (read $1)), ['h']) } 

| var                      
{ (var (read $1), ['d','h'])}

| prop                     
{ (prop (read $1), []) } 

| true                     
{ (taut, []) } 

| false                    
{ (neg taut, []) } 

| '(' Formula ')'          
{ $2 }

Formulas : 
  Formulas ';' Formula      
{let {
    (lf,ll) = $1;
    (f,l) = $3;
} in ((singletonClause(at (inputNom 0) f)):lf, ll++l) }
| Formula                   
{let (f,l) = $1 in  ([singletonClause(at (inputNom 0) f)], l) } 


{
happyError :: [(HyLoToken, FilePos)] -> a
happyError []          = error "Unexpected end of file!"
happyError ((_, fp):_) = error ("Parse error near line " ++
                                   (show $ line fp) ++
                                   ", col. " ++
                                   (show $ col fp))
}
     
