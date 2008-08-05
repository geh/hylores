module HyLoRes.Formula.Util ( isTrivTrue, isTrivFalse, isAtNegLit )

where

import HyLo.Formula.NNF.TypeLevel ( Spec(..) )

import HyLoRes.Formula ( Formula, At, Nom, flatten,
                         specialize )

isTrivFalse :: Formula (At Nom f) -> Bool
isTrivFalse f = case specialize f of
                    AtNegTop{}  -> True
                    AtNegNom f' -> (uncurry (==) . flatten) f'
                    _           -> False

isTrivTrue :: Formula (At Nom f) -> Bool
isTrivTrue f = case specialize f of
                   AtTop{}  -> True
                   AtNom f' -> (uncurry (==) . flatten) f'
                   _        -> False

isAtNegLit :: Formula (At Nom f) -> Bool
isAtNegLit f = case specialize f of
                   AtNegProp{} -> True
                   AtNegNom{}  -> True
                   _           -> False
