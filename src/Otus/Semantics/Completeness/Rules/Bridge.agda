{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Rules.Bridge where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Validity
open import Otus.Semantics.Completeness.Relation.Evaluation

open Product
open Related
open Layer using (PERUnivLift; PERF)

private
  variable
    Γ : Context
    X Y t t′ : Obj
    f g : Comp
    u : Universe
    ρ θ : Env

validLift : Γ ⊨ X ≡ Y ∷ Uo u → Γ ⊨ LiftT X ≡ LiftT Y ∷ Uv u
validLift {u = u} (_ , p) = lsuc u , λ e → let related l r h = asTypes (p e)
  in asTerms (related (ETmLift l) (ETmLift r) (PERUnivLift h))

validQuote : Γ ⊨ t ≡ t′ ∷ X → Γ ⊨ Quote t ≡ Quote t′ ∷ LiftT X
validQuote (u , p) = u , λ e → let atType (related l r h) (related a b q) = p e
  in atType (related (ETmLift l) (ETmLift r) (PERUnivLift h)) (related (ETmQuote a) (ETmQuote b) (PERQuote q))

-- The target annotation supplies the type for both neutral branches.
-- Read the entire producer at F [Lift X], preserving a return if present.
spliceNe : ∀ {u T W v w} {l : SpliceHead v} {r : SpliceHead w} (d : T ~ W ∈ ⟦Univ⟧ u) →
  v ~ w ∈ ⟦El⟧ (PERF {k = 0} (PERUnivLift d)) → NSplice T l ~ NSplice W r ∈ Ne
spliceNe {u} d h x = let
    A , l , r = Readback.readType u d x
    a , p , q = Readback.readTerm u (PERF {k = 0} (PERUnivLift d)) h x
  in Splice A a , RbNSplice l p , RbNSplice r q

private
  runSplice : (d : ρ ∣ θ ⊨[ u ] X ≡ Y) →
    Related (⟦ f ⟧ ρ ⇝_) (⟦ g ⟧ θ ⇝_) (At.El u (PERF {k = 0} (PERUnivLift (result d)))) →
    Related (⟦ Splice X f ⟧ ρ ⇝_) (⟦ Splice Y g ⟧ θ ⇝_) (At.El u (result d))
  runSplice (related l r d) (related a b (returns (PERQuote h))) =
    related (ETmSplice l a ESplice) (ETmSplice r b ESplice) h
  runSplice {u = u} (related l r d) (related a b h@(returns (PERLiftNe _))) =
    related (ETmSplice l a ESpliceRetN) (ETmSplice r b ESpliceRetN) (Readback.reflectNe u d (spliceNe d h))
  runSplice {u = u} (related l r d) (related a b h@(blocked _)) =
    related (ETmSplice l a ESpliceN) (ETmSplice r b ESpliceN) (Readback.reflectNe u d (spliceNe d h))

validSplice : Γ ⊨ X ≡ Y → Γ ⊨ f ≡ g ∷ Free 0 (LiftT X) → Γ ⊨ Splice X f ≡ Splice Y g ∷ X
validSplice (u , p) (_ , q) = u , λ e → let
    d = p e
    input = related (ETmFree {j = 0} (ETmLift (runₗ d))) (ETmFree (ETmLift (runᵣ d)))
                    (PERF (PERUnivLift (result d)))
    atType ty (related a b h) = q e
    related l r v = runSplice d (related a b (retypeₗ ty input h))
    sameTarget = leftTypes p e
  in atType sameTarget (related l r (retypeₗ d sameTarget v))
