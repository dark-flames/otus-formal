{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Stability where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.Semantics.Completeness.Relation.PER using (_~_∈_)
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.TwoLevel.Semantics.Soundness.Nat
open import Otus.TwoLevel.Semantics.Soundness.Weakening
open import Otus.TwoLevel.Semantics.Soundness.Relation

open GluedTy
open GluedTm
open Layer using (PERUnivNat; PERUnivId; PERUnivLift; PERUnivSig₀; PERUnivSig₁; PERUnivSigma; PERU; PERF; PERUnivUniv; PERUnivPi; PERUnivNe)
open Product
open PropositionalEq
open Unit

private
  variable
    u : Universe
    Γ Δ : Context
    A B a b : Tm _
    T W′ v : Dom _
    n : ℕ

typeChange : ∀ {u s} {T : Dom s} {W′ Γ A B} → (p : T ~ W′ ∈ ⟦Univ⟧ u) → Γ ⊢ A ≡ⱼ B → RealTy p Γ A → RealTy p Γ B
typeChange {u} {s} {Γ = Γ} {A} {B} p eq (glueTy _ read h) = glueTy (proj₂ (tyEqWf eq)) (typeEqAt eq read) (change p h)
  where
    change : ∀ {T W′ : Dom s} (p : T ~ W′ ∈ ⟦Univ⟧ u) → Observations.typeShape (gluing p) Γ A →
      Observations.typeShape (gluing p) Γ B
    change PERUnivNat _ = tt
    change PERUnivSig₀ _ = tt
    change (PERUnivSig₁ dom) h r = let D , view , d = h r
      in D , tyEqTrans (tyEqSym (tyEqSubst₁ eq (wkSub r))) view , d
    change (PERUnivId _ _ _ _) _ = tt
    change (PERUnivLift dom) h r = let D , view , d = h r
      in D , tyEqTrans (tyEqSym (tyEqSubst₁ eq (wkSub r))) view , d
    change (PERU dom) h r = let D , view , d = h r
      in D , tyEqTrans (tyEqSym (tyEqSubst₁ eq (wkSub r))) view , d
    change (PERUnivSigma dom cod) h r = let D , C , view , d , c = h r
      in D , C , tyEqTrans (tyEqSym (tyEqSubst₁ eq (wkSub r))) view , d , c
    change (PERF _) _ = tt
    change (PERUnivNe _) _ = tt
    change (PERUnivUniv _) _ = tt
    change (PERUnivPi dom cod) h r = let D , C , view , d , c = h r
      in D , C , tyEqTrans (tyEqSym (tyEqSubst₁ eq (wkSub r))) view , d , c

typeWeak : ∀ {u s} {T : Dom s} {W′ Γ A Δ n} → (p : T ~ W′ ∈ ⟦Univ⟧ u) → RealTy p Γ A → (r : Wk Δ n Γ) →
  RealTy p Δ (A [ drop n ]ₑ)
typeWeak {u} {s} {Γ = Γ} {A = X} {Δ} {n} p (glueTy A read h) r = glueTy (tySubst A (wkSub r)) (typeWk A read r) (weak p h)
  where
    weak : ∀ {T W′ : Dom s} (p : T ~ W′ ∈ ⟦Univ⟧ u) → Observations.typeShape (gluing p) Γ X →
      Observations.typeShape (gluing p) Δ (X [ drop n ]ₑ)
    weak PERUnivNat _ = tt
    weak PERUnivSig₀ _ = tt
    weak (PERUnivSig₁ dom) h s = let D , view , d = h (wkComp r s)
      in D , tyEqTrans (wkTyComp A r s) view , d
    weak (PERUnivId _ _ _ _) _ = tt
    weak (PERUnivLift dom) h s = let D , view , d = h (wkComp r s)
      in D , tyEqTrans (wkTyComp A r s) view , d
    weak (PERU dom) h s = let D , view , d = h (wkComp r s)
      in D , tyEqTrans (wkTyComp A r s) view , d
    weak (PERUnivSigma dom cod) h s = let D , C , view , d , c = h (wkComp r s)
      in D , C , tyEqTrans (wkTyComp A r s) view , d , c
    weak (PERF _) _ = tt
    weak (PERUnivNe _) _ = tt
    weak (PERUnivUniv _) _ = tt
    weak (PERUnivPi dom cod) h s = let D , C , view , d , c = h (wkComp r s)
      in D , C , tyEqTrans (wkTyComp A r s) view , d , c

termChange : ∀ {u s} {T : Dom s} {W′ Γ a b A B v} → (p : T ~ W′ ∈ ⟦Univ⟧ u) → Γ ⊢ a ≡ⱼ b ∷ A →
  Γ ⊢ A ≡ⱼ B → RealTm p Γ a A v → RealTm p Γ b B v
termChange {u} {s} {Γ = Γ} {a} {b} {A} {B} {v} p eq AB t = glueTm (TmTyConv (proj₂ (tmEqWf eq)) AB) (typeChange p AB (gluedType t))
                              (normalEq eq AB (termReadback t)) (change p t)
  where
    change : ∀ {T W′ : Dom s} (p : T ~ W′ ∈ ⟦Univ⟧ u) → RealTm p Γ a A v →
      Observations.termShape (gluing p) Γ b B v
    change PERUnivNat t = natRealEq (TmEqSym (TmEqConv eq (readTyAt (formed (gluedType t)) (quoteType (gluedType t)) RbNat))) (termData t)
    change PERUnivSig₀ _ = tt
    change (PERUnivSig₁ dom) t r g = let
        d = wkSub r
        conv = tyEqSubst₁ AB d
        D , x , view , data′ = termData t r (TmEqTrans (tmEqSubst₁ eq d) (tmEqConv' g conv))
      in D , x , tyEqTrans (tyEqSym conv) view , data′
    change (PERUnivId _ _ _ _) _ = tt
    change (PERUnivLift dom) t r g = let
        d = wkSub r
        conv = tyEqSubst₁ AB d
        D , x , view , data′ = termData t r (TmEqTrans (tmEqSubst₁ eq d) (tmEqConv' g conv))
      in D , x , tyEqTrans (tyEqSym conv) view , data′
    change (PERU dom) t r g = let
        d = wkSub r
        conv = tyEqSubst₁ AB d
        D , x , view , data′ = termData t r (TmEqTrans (tmEqSubst₁ eq d) (tmEqConv' g conv))
      in D , x , tyEqTrans (tyEqSym conv) view , data′
    change (PERUnivSigma dom cod) t r g = let
        d = wkSub r
        conv = tyEqSubst₁ AB d
        D , C , x , y , view , data′ = termData t r (TmEqTrans (tmEqSubst₁ eq d) (tmEqConv' g conv))
      in D , C , x , y , tyEqTrans (tyEqSym conv) view , data′
    change (PERF _) t r g = let
        d = wkSub r
      in termData t r (TmEqTrans (tmEqSubst₁ eq d) (tmEqConv' g (tyEqSubst₁ AB d)))
    change (PERUnivNe _) t = tt
    change (PERUnivUniv {j = j} lt) t with termData t
    ... | q , h = q , toLower lt q (typeChange q
      (tyEqJdg (univ j) (TmEqConv eq (readTyAt (formed (gluedType t)) (quoteType (gluedType t)) RbUniv))) (fromLower lt q h))
    change (PERUnivPi dom cod) t r arg view g a B BX = let
        d = wkSub r
        conv = tyEqSubst₁ AB d
      in termData t r arg (tyEqTrans conv view) (TmEqTrans (tmEqSubst₁ eq d) (tmEqConv' g conv)) a B BX

termWeak : ∀ {u s} {T : Dom s} {W′ Γ a A v Δ n} → (p : T ~ W′ ∈ ⟦Univ⟧ u) → RealTm p Γ a A v →
  (r : Wk Δ n Γ) → RealTm p Δ (a [ drop n ]ₑ) (A [ drop n ]ₑ) v
termWeak {u} {s} {Γ = Γ} {a} {A} {v} {Δ} {n} p t r = glueTm (TmSubst (typed t) (wkSub r)) (typeWeak p (gluedType t) r)
                        (normalWk (typed t) (termReadback t) r) (weak p t)
  where
    weak : ∀ {T W′ : Dom s} (p : T ~ W′ ∈ ⟦Univ⟧ u) → RealTm p Γ a A v →
      Observations.termShape (gluing p) Δ (a [ drop n ]ₑ) (A [ drop n ]ₑ) v
    weak PERUnivNat t = natRealWk (termData t) r
    weak PERUnivSig₀ _ = tt
    weak (PERUnivSig₁ dom) t s g = let
        conv = wkTyComp (tmWfTy (typed t)) r s
        eq = wkTmComp (typed t) r s
        D , x , view , data′ = termData t (wkComp r s) (TmEqConv (TmEqTrans (TmEqSym eq) g) conv)
      in D , x , tyEqTrans conv view , data′
    weak (PERUnivId _ _ _ _) _ = tt
    weak (PERUnivLift dom) t s g = let
        conv = wkTyComp (tmWfTy (typed t)) r s
        eq = wkTmComp (typed t) r s
        D , x , view , data′ = termData t (wkComp r s) (TmEqConv (TmEqTrans (TmEqSym eq) g) conv)
      in D , x , tyEqTrans conv view , data′
    weak (PERU dom) t s g = let
        conv = wkTyComp (tmWfTy (typed t)) r s
        eq = wkTmComp (typed t) r s
        D , x , view , data′ = termData t (wkComp r s) (TmEqConv (TmEqTrans (TmEqSym eq) g) conv)
      in D , x , tyEqTrans conv view , data′
    weak (PERUnivSigma dom cod) t s g = let
        conv = wkTyComp (tmWfTy (typed t)) r s
        eq = wkTmComp (typed t) r s
        D , C , x , y , view , data′ = termData t (wkComp r s) (TmEqConv (TmEqTrans (TmEqSym eq) g) conv)
      in D , C , x , y , tyEqTrans conv view , data′
    weak (PERF _) t s g = let
        conv = wkTyComp (tmWfTy (typed t)) r s
        eq = wkTmComp (typed t) r s
      in termData t (wkComp r s) (TmEqConv (TmEqTrans (TmEqSym eq) g) conv)
    weak (PERUnivNe _) t = tt
    weak (PERUnivUniv lt) t with termData t
    ... | q , h = q , toLower lt q (typeWeak q (fromLower lt q h) r)
    weak (PERUnivPi dom cod) t s arg view g a B BX = let
        conv = wkTyComp (tmWfTy (typed t)) r s
        eq = wkTmComp (typed t) r s
      in termData t (wkComp r s) arg (tyEqTrans (tyEqSym conv) view) (TmEqConv (TmEqTrans (TmEqSym eq) g) conv) a B BX
