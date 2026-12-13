{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Rules.Universe where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.Semantics.Completeness.Relation.PER using (_~_∈_; _~_∈ᵣ_)
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.TwoLevel.Semantics.Soundness.Nat
open import Otus.TwoLevel.Semantics.Soundness.Weakening
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Coherence
open import Otus.TwoLevel.Semantics.Soundness.Environment

open Product
open GluedTy
open GluedTm
open Realizer
open Unit

private
  variable
    Γ : Context
    A a : Tm _
    T v : Dom _
    u : Universe

natType : Γ ⊢ A ≡ⱼ Nat → RealTy (Layer.PERUnivNat {i = 0}) Γ A
natType eq = glueTy (proj₁ (tyEqWf eq)) (λ r → Nat , RbNat , tyEqTrans (tyEqSubst₁ eq (wkSub r)) (tyEqNatSubst (wkSub r))) tt

universeType : ∀ u → Γ ⊢ A ≡ⱼ Univ u → RealTy (universeCode (Universe.level u)) Γ A
universeType (univ i) eq = glueTy (proj₁ (tyEqWf eq))
  (λ r → Univ (univ i) , RbUniv , tyEqTrans (tyEqSubst₁ eq (wkSub r)) (tyEqUSubst (wkSub r))) tt

inUniverse : ∀ {u s} {T : Dom s} {Γ a A} → (p : T ~ T ∈ ⟦Univ⟧ u) → RealTy p Γ a → Γ ⊢ a ∷ A → Γ ⊢ A ≡ⱼ Univ u →
  NormalAt Γ a A (↓ T ∷ VUniv u) → Realizer Γ a A T (VUniv u)
inUniverse {u = univ i} p real a eq norm = realizes (universeCode i) p
  (glueTm a (universeType (univ i) eq) norm (p , real))

natTerm : ValidTerm Γ Nat (Univ univ₀)
natTerm env = let
    s = envTyped env
    eq = TmEqNatSubst s
    ty = TmSubst (TmNat (sbWfCodomain s)) s
    base : NormalAt _ Nat (Univ univ₀) (↓ VNat ∷ VUniv univ₀)
    base = λ r → Nat , RbTy RbNat , tmEqConv' (TmEqNatSubst (wkSub r)) (tyEqUSubst (wkSub r))
    norm = normalEq (TmEqSym eq) (tyEqSym (tyEqUSubst s)) base
  in instanceTm ETmUniv ETmNat (inUniverse Layer.PERUnivNat (natType (tyEqNatSubst s)) ty (tyEqUSubst s) norm)

universeTerm : ∀ {s} u → ValidTerm Γ (Univ {s} u) (Univ (lsuc u))
universeTerm {s = pol} u env = let
    s = envTyped env
    ty = TmSubst (TmUniv (sbWfCodomain s)) s
    base : NormalAt _ (Univ {pol} u) (Univ (lsuc u)) (↓ VUniv u ∷ VUniv (lsuc u))
    base = λ r → Univ u , RbTy RbUniv , tmEqConv' (TmEqUSubst (wkSub r)) (tyEqUSubst (wkSub r))
    norm = normalEq (TmEqSym (TmEqUSubst s)) (tyEqSym (tyEqUSubst s)) base
  in instanceTm ETmUniv ETmUniv (inUniverse (universeCode (Universe.level u)) (universeType u (tyEqUSubst s)) ty (tyEqUSubst s) norm)

cumTerm : ValidTerm Γ A (Univ u) → ValidTerm Γ A (Univ (lsuc u))
cumTerm {A = A} {u = u} f {Δ} {σ} env with f env
... | instanceTm {value = T} ETmUniv a (realizes p h t) = let
    s = envTyped env
    q , real = universeData p t
    large = liftTypes q
    ty = tmTyConv' (TmCum (TmTyConv (typed t) (tyEqUSubst s))) (tyEqUSubst s)
    norm : NormalAt Δ (A [ σ ]ₑ) (Univ (lsuc u) [ σ ]ₑ) (↓ T ∷ VUniv (lsuc u))
    norm = λ r → let b , rb , eq = termReadback t r
                     small = tyEqTrans (tyEqSubst₁ (tyEqUSubst s) (wkSub r)) (tyEqUSubst (wkSub r))
                     big = tyEqTrans (tyEqSubst₁ (tyEqUSubst s) (wkSub r)) (tyEqUSubst (wkSub r))
                 in b , up rb , tmEqConv' (TmEqCum (TmEqConv eq small)) big
  in instanceTm ETmUniv a (inUniverse large (Coherent.ty u q q large real) ty (tyEqUSubst s) norm)
  where
    up : ∀ {s} {T : Dom s} {k b} → ⌈ ↓ T ∷ VUniv u ⌉ k ≡ᵣ b → ⌈ ↓ T ∷ VUniv (lsuc u) ⌉ k ≡ᵣ b
    up (RbTy r) = RbTy r

atNat : Γ ⊢ A ≡ⱼ Nat → NatReal Γ a v → v ~ v ∈ᵣ At.El univ₀ Layer.PERUnivNat → Realizer Γ a A v VNat
atNat eq n h = let
    t = natTyped n
    norm = normalEq (tmEqRefl t) (tyEqSym eq) (natRealNormal n)
  in realizes {level = univ₀} Layer.PERUnivNat h (glueTm (tmTyConv' t eq) (natType eq) norm n)

readUniverse : ∀ {Δ σ ρ} → GluedEnv Δ Γ σ ρ → TermInstance Δ σ ρ A (Univ u) → ⟦ A ⟧ ρ ⇝ T →
  Σ[ B ∈ Tm _ ] ⌈ T ⌉ᵗʸ (ctxLength Δ) ≡ᵣ B × Δ ⊢ A [ σ ]ₑ ≡ⱼ B ∷ Univ u
readUniverse env (instanceTm ETmUniv a (realizes _ _ t)) a′ with PropositionalEq.refl ← evalCong PropositionalEq.refl PropositionalEq.refl a a′
  with termReadback t (wkId (tmWfCtx (typed t)))
... | b , rb@(RbTy r) , _ = b , r , TmEqConv (readAt (typed t) (termReadback t) rb) (tyEqUSubst (envTyped env))
