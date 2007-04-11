----------------------------------------------------
--                                                --
-- RuleMetadata.hs:                               --
-- Miscelaneous rule data/info, that probably     --
-- should go in Rules.hs but didn't work due to   --
-- mutually recursive modules and the 'deriving'  --
-- clause....                                     --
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

module RuleMetadata(RuleId(..), ruleIdRange, PremiseType(..), opposite)

where

import Data.Ix

data RuleId = R_ResP     -- Resolution on propositions
            | R_ResN     -- Resolution on nominals
            | R_ResB     -- Resolution on boxes
            | R_ResBI    -- Resolution on "past" boxes
            | R_Box      -- ([r]) rule
            | R_Dia      -- (<r>) rule (using nom function)
            | R_Down     -- Down arrow elimination
            | R_ParP     -- Ordered paramodulation on (the labels of) propositions (literals)
            | R_ParN     -- Ordered paramodulation on (the labels of) nominals (literals)
            | R_ParSubsN -- Full ordered paramodulation on equalities when main premise is subsumed
            | R_ParR     -- Ordered paramodulation on the labels of relations
            | R_ParSubsR -- Extendend ordered paramodulations on relations when main premise is subsumed
            | R_ParB     -- Ordered paramodulation on the labels of relations (but replacing inner nominals too)
            | R_ParSubsB -- Full ordered paramodulation on boxes when main premise is subsumed
            | R_Disj     -- Disjunction elimination
            | R_Conj     -- Conjunction elimination
        deriving(Eq, Ord, Ix, Show)

ruleIdRange :: (RuleId, RuleId)
ruleIdRange = (R_ResP, R_Conj)

data PremiseType = Main | Side
        deriving(Show)

opposite :: PremiseType -> PremiseType
opposite Main = Side
opposite Side = Main