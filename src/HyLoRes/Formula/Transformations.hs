module HyLoRes.Formula.Transformations ( fromSimpleSig, embedUnivMod )

where

import Control.Applicative ( (<$>) )
import Control.Monad.State ( runState, get, put, liftM2 )

import qualified Data.Set as Set

import qualified HyLo.Formula          as F
import qualified HyLo.Signature.Simple as S

import HyLoRes.Formula ( IsOrdering,
                         NomSymbol, inputNom, evalPoint, spyU,
                         PropSymbol(..),
                         RelSymbol(..),
                         VarSymbol(..) )

fromSimpleSig :: F.Formula S.NomSymbol S.PropSymbol S.RelSymbol S.StateVar
              -> F.Formula (NomSymbol  cmp)
                           (PropSymbol cmp)
                           (RelSymbol  cmp)
                           (VarSymbol  cmp)
fromSimpleSig = F.mapSig mapNom mapProp mapRel mapVar
    where mapNom  (S.NomSymbol    i)  = inputNom (fromIntegral i)
          mapProp (S.PropSymbol   p) = Prop p
          mapRel  (   S.RelSymbol r) = Rel r
          mapRel  (S.InvRelSymbol r) = RelInv r
          mapVar  (S.StateVar     x) = Var x

embedUnivMod :: IsOrdering cmp
             => [F.Formula (NomSymbol  cmp)
                           (PropSymbol cmp)
                           (RelSymbol  cmp)
                           (VarSymbol  cmp)]
             -> [F.Formula (NomSymbol  cmp)
                           (PropSymbol cmp)
                           (RelSymbol  cmp)
                           (VarSymbol  cmp)]
embedUnivMod fs = case runState (mapM embed fs) (Set.empty,Set.empty,False) of
                    (  _, ( _, _, False)) -> fs
                    (fs', (ns,rs, True))  -> concat [fs',
                                                     mkAxiomsN $ Set.toList ns,
                                                     mkAxiomsR $ Set.toList rs]
   where embed  F.Top         = return F.Top
         embed  F.Bot         = return F.Bot
         embed (F.Prop p)     = return (F.Prop p)
         embed (F.SVar x)     = return (F.SVar x)
         embed (F.Nom  n)     = do addNom n; return (F.Nom  n)
         --
         embed (F.Neg  f)     = F.Neg <$> embed f
         --
         embed (f F.:&: g)    = liftM2  (F.:&:)   (embed f) (embed g)
         embed (f F.:|: g)    = liftM2  (F.:|:)   (embed f) (embed g)
         embed (f F.:-->: g)  = liftM2 (F.:-->:)  (embed f) (embed g)
         embed (f F.:<-->: g) = liftM2 (F.:<-->:) (embed f) (embed g)
         --
         embed (F.Diam r f)   = do addRel r; F.Diam r <$> embed f
         embed (F.Box  r f)   = do addRel r; F.Box  r <$> embed f
         --
         embed (F.Atv x f)    = F.Atv x <$> embed f
         embed (F.At  n f)    = do addNom n; F.At  n <$> embed f
         --
         embed (F.A f)        = do univHit; F.At spyU . F.Box  Univ <$> embed f 
         embed (F.E f)        = do univHit; F.At spyU . F.Diam Univ <$> embed f
         --
         embed (F.Down x f)   = F.Down x <$> embed f
         --
         addNom n = do (ns, rs, b) <- get; put (Set.insert n ns, rs, b)
         addRel r = do (ns, rs, b) <- get; put (ns, Set.insert r rs, b)
         univHit  = do (ns, rs, _) <- get; put (ns, rs, True)
         --
         mkAxiomsN ns = [F.At spyU . F.Diam Univ $ F.Nom n | n <- evalPoint:ns]
         mkAxiomsR rs = [F.At spyU . F.Box Univ . F.Box r $ reachable | r <- rs]
             where reachable = F.Down x . F.At spyU . F.Diam Univ $ F.SVar x
                       where x = Var 1

