----------------------------------------------------
--                                                --
-- CommandLine.hs:                                --
-- Functions that handle command line processing  --
-- and presentation
--                                                --
----------------------------------------------------

{-
Copyright (C) HyLoRes 2002-2006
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

module CommandLine (
    CmdLineParams,

    showHelp, parseParams, getConf, initialParams,

    paramsOk,
    filename,
    logState, logRules, saveSat,
    complexityStr, selFuncStr,
    maxtimeout, configureStats
) where

import Control.Monad(liftM)

import Char(isDigit)

import ClausesClauseSet(ComplexityParamStr)
import SelFunctions(SelFuncString)
import Cparser(cParser)
import Clexer(cLexer)
import Statistics(Statistics, mkStats,
                  UniqueMetric, rawClausesGenerated, nonFwSubsumedClausesGenerated,
                  premisesSubsumedByConsequents, ruleApplicationCount, averageGivenClauseSize)


data CmdLineParams = CLP {
           paramsOk      :: Bool,
           filename      :: String,
           logState      :: Bool,
           logRules      :: Bool,
           saveSat       :: Bool,
           complexityStr :: ComplexityParamStr,
           selFuncStr    :: SelFuncString,
           maxtimeout    :: Integer,
           statsStr      :: String
         } deriving (Show)

initialParams :: CmdLineParams
initialParams = CLP {paramsOk = False,
                     filename = "no file name",
                     logState = False,
                     logRules = False,
                     saveSat = False,
                     complexityStr = "sDMBLV",
                     selFuncStr = "dboan",
                     maxtimeout = 0,
                     statsStr = "rgG:0:ac"}

initialParamsStr :: String
initialParamsStr = concat ["% This is the default configuration file for hylores\n",
                           "% Possible valriables to set are:\n",
                           "% Filename = [file of the formula to resolve]\n",
                           "% Timeout = [in seconds, 0 = no timeout]\n",
                           "% Clauseorder = [order to use in Clauses, any combination of the following: \n",
                           "%                  s = size of the clause \n",
                           "%                  v = number of literals appearing in the clause\n",
                           "%                  V = number of literals in the distinguished formula\n",
                           "%                  d = maximum modal depth of formulas in the clause\n",
                           "%                  D = maximum modal depht of the distinguished formula\n",
                           "%                  l = minimum prefix level of formulas in the clause \n",
                           "%                  L = minimum prefix level of the distinguished formula \n",
                           "%                  M = 1 if the distinguished formula is a @diamond, 0 otherwise \n",
                           "%                  B = 1 if the distinguished formula is a @box, 0 otherwise] \n",
                           "% Selectionfunctions = [selection function, any combination of the following:]",
                           "%                   TO COMPLETE  \n",
                           "% Showrules = [Show rules during resolution, True | False]\n",
                           "% Showstate = [Show internal state during resolution, True | False]\n",
                           "% saveSat = [Save saturated set when finished if formula is satisfiable, True | False]\n",
                           "% statistics = [statistics to print]\n",
                           "\n",
                           "Timeout = ", show $ maxtimeout initialParams, " \n",
                           "Clauseorder = ", complexityStr initialParams, "\n",
                           "Selectionfunction = ", selFuncStr initialParams, "\n",
                           "Showrules = ", show $ logRules initialParams, "\n",
                           "Showstate = ", show $ logState initialParams, "\n",
                           "Savesat = ", show $ saveSat initialParams, "\n",
                           "Statistics = ", statsStr initialParams, "\n"]


{- parseParams: Given

   - a string containing the command line

  parses the command line parameters and returns a CmdLineParams structure
 -}

parseParams :: CmdLineParams -> [String] -> CmdLineParams
parseParams clp  []          = clp
parseParams clp ("-t":[])    = clp{paramsOk = False}
parseParams clp ("-t":t:xs)  = parseParams clp{maxtimeout = (read t)} xs
parseParams clp ("-o":[])    = clp{paramsOk = False}
parseParams clp ("-o":c:xs)  = parseParams clp{complexityStr = c} xs
parseParams clp ("-sf":[])   = clp{paramsOk = False}
parseParams clp ("-sf":s:xs) = parseParams clp{selFuncStr = s} xs
parseParams clp ("-s":xs)    = parseParams clp{logState = True} xs
parseParams clp ("-r":xs)    = parseParams clp{logRules = True} xs
parseParams clp ("-ss":xs)   = parseParams clp{saveSat = True} xs
parseParams clp ("-st":[])   = clp{paramsOk = False}
parseParams clp ("-st":s:xs) = if (validStats s)
                                   then parseParams clp{statsStr=s} xs
                                   else clp{paramsOk = False}
parseParams clp ("-f":[])    = clp{paramsOk = False}
parseParams clp ("-f":f:xs)  = parseParams clp{filename = f, paramsOk = True} xs
parseParams clp  _           = clp{paramsOk = False}


{- defineParams: Rewrites the configuration in Params using L, where
- a Params structure p (previous parameters)
- a list L of pairs (Variable, Value) -}

defineParams :: CmdLineParams -> [(String,String)] -> CmdLineParams
defineParams p [] = p
defineParams p ((f,v):s) =
  case f of "file"       ->  defineParams p{filename      = v} s
            "timeout"    ->  defineParams p{maxtimeout       = read v} s
            "co"         ->  defineParams p{complexityStr = v} s
            "sf"         ->  defineParams p{selFuncStr    = v} s
            "sr"         ->  defineParams p{logRules      = read v} s
            "ss"         ->  defineParams p{logState      = read v } s
            "savesat"    ->  defineParams p{saveSat = read v} s
            "statistics" ->  defineParams p{statsStr = v} s
            unknown      -> error ("Can't Happen!: Unknown configuration parameter " ++ show unknown ++ " \n")


{- getConf: reads file .hyloresrc for configuration if it exists,
otherwise it creates the file with default values and warns
the user -}

getConf :: CmdLineParams -> IO CmdLineParams
getConf p =
  catch getConf' (\_ -> createConf)
      where getConf' = do fconf <- readFile ".hyloresrc"
                          putStr "Reading parameters from .hyloresrc\n"
                          return (defineParams p (cParser (cLexer fconf)))
            createConf = do writeFile ".hyloresrc" initialParamsStr
                            putStr "File .hyloresrc does not exists.\n"
                            putStr "Writing default configuration file.\n"
                            return p



{- showHelp: print a short help for the program -}

showHelp :: IO ()

showHelp = putStrLn (unlines usage)
    where usage = ["HyLoRes 2.1",
                  "C. Areces, D.Gorin and J. Heguiabehere. (c) 2002-2005.",
                  "",
                  "Usage: hylores -f file_name [-t <t>|-o <c>|-sf <f>|-ss|-st <s>|-r|-s]",
                  "",
                  "-t secs   : Timeout in seconds.",
                  "-o string : Sets the criteria for the given clause selection (default is " ++ (complexityStr defaultParams) ++ ").",
                  "-sf string: Sets the selection function to use (default is " ++ (selFuncStr defaultParams) ++ ").",
                  "-ss       : Save saturated set",
                  "-st string: Configure statistics",
                  "-r        : Prints rules.",
                  "-s        : Prints the internal state: Clauses, InUse, and New.",
                  "",
                  "This program is distributed in the hope that it will be useful,",
                  "but WITHOUT ANY WARRANTY; without even the implied warranty of",
                  "MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the",
                  "GNU General Public License for more details."]
          defaultParams = initialParams

metrics :: [(Char, IO UniqueMetric)]
metrics = [('g', rawClausesGenerated),
           ('G', nonFwSubsumedClausesGenerated),
           ('c', premisesSubsumedByConsequents),
           ('r', ruleApplicationCount),
           ('a', averageGivenClauseSize)]

parseStats :: String -> Maybe (String, Maybe (Int, String))
parseStats s
    | allMetricsExist fmIds &&
      (null opIms ||
       if (null inter)
           then (null imIds)
           else (all isDigit inter &&
                 allMetricsExist imIds')) = Just (fmIds,inspectionStats)
    | otherwise                           = Nothing
--    | otherwise                          = error (show (fmIds, opIms))
    where (fmIds,opIms)   = break (== ':') s
          (inter,imIds)   = break (== ':') (tail opIms)
          imIds'          = tail imIds
          allMetricsExist = all (`elem` validMetrics)
          validMetrics    = (fst . unzip) metrics
          inspectionStats = if ( null inter )
                                then Nothing
                                else Just (read inter, imIds)


{- validStats: says if a statatistics-configuration-string is valid.
   The string is a sequence of chars that represent metrics, optionally
   followed by a colon, a number, another colon, and the sequence of
   inspection metrics -}
validStats :: String -> Bool
validStats = (Nothing /=) . parseStats

{- statistics: Given
    - a CmdLineParams clp with a valid statistics string,
      builds a proper Statistics instance -}
configureStats :: CmdLineParams -> IO Statistics
configureStats clp =
    do
      let Just (fmIds,ims) = parseStats (statsStr clp)
      --
      fms   <- filterMetrics fmIds
      iifms <- maybe (return Nothing) (liftM Just) $ fmap (\(a,b) -> return . (,) a =<< filterMetrics b) ims
      --
      mkStats fms iifms

filterMetrics :: String -> IO [UniqueMetric]
filterMetrics s = mapM snd (filter (\(c,_) -> c `elem` s) metrics)
