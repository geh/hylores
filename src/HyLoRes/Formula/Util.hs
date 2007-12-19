module HyLoRes.Formula.Util ( isTrivTrue, isTrivFalse, isAtNegLit )

where

import HyLoRes.Formula ( Formula, At, Nom, flatten,
                         doCase, defaultIs, AtFormulaCases(..) )

isTrivFalse :: Formula (At Nom f) -> Bool
isTrivFalse f = doCase f (defaultIs (const False)){
                          atNegTop = const True,
                          atNegNom = uncurry (==) . flatten
                         }

isTrivTrue :: Formula (At Nom f) -> Bool
isTrivTrue f = doCase f (defaultIs (const False)){
                            atTop = const True,
                            atNom = uncurry (==) . flatten
                         }

isAtNegLit :: Formula (At Nom f) -> Bool
isAtNegLit f = doCase f (defaultIs (const False)){atNegProp = const True,
                                                  atNegNom  = const True}
