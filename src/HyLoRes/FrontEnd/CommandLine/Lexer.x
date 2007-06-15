{
{-# OPTIONS_GHC -w #-}
module HyLoRes.FrontEnd.CommandLine.Lexer (cLexer, Token(..), PosToken) where


}

%wrapper "posn"

$digit = 0-9                    -- digits
$alpha = [a-zA-Z]               -- alphabetic characters

tokens :-

  $white+                               ;
  \%.*                                  ;

  [Tt]rue                        { tok (TF "True") }
  [Ff]alse                       { tok (TF "False") }

  \=                             { tok Eq }

  [Ff]ile                        { tok File }
  [Tt]imeout                     { tok Timeout }
  [Ss]how[Rr]ules                { tok ShowR }
  [Ss]how[Ss]tate                { tok ShowS }
  [Ss]ave[Ss]at                  { tok SaveSat }

  [Ss]tatistics                  { tok Stats }
  [gGcra]+(\:[$digit]+\:[gGcra]+)?
 |\:[$digit]+\:[gGcra]+          { \p s -> tok' (StatsValue s) p }

  [Cc]lause[Oo]rder              { tok ClauseOrder }
  [svVdDlLMB]+                   { \p s -> tok' (ClOrValue s) p }

  [Ss]election[Ff]unction        { tok SFunction }
  [Lnaodb]+                      { \p s -> tok' (SFValue s) p }

  [$digit]+                      { \p s -> tok' (Num s) p }

  \".+\"                         { \p s -> tok' (FileName . init . tail $ s) p }


{
data Token =
    Eq | TF String | Num String | FileName String | File | Timeout |
    ClauseOrder | ClOrValue String | SFunction | SFValue String |
    ShowR | ShowS | SaveSat | Stats | StatsValue String
  deriving (Eq, Show, Read)

type PosToken = (Token, Int, Int)

cLexer :: String -> [(Token, Int, Int)]
cLexer = alexScanTokens

-- Token builder:
tok  t p s = tok' t p             -- discards the s (this is sugar)
tok' t (AlexPn _ l c) = (t, l, c) -- used when you need to access the s
}
