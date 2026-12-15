{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Relation where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Semantics.Completeness.Relation.PER using (_~_∈_; _~_∈ᵣ_)
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Univ
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Soundness.Nat
open import Otus.Semantics.Soundness.Weakening

open Optional using (just; nothing)

open Product
open PropositionalEq
open Unit
open Related
open Layer using (PERUnivNat; PERUnivId; PERUnivLift; PERUnivSig₀; PERUnivSig₁; PERUnivSigma; PERU; PERF; PERUnivUniv; PERUnivPi; PERUnivNe)

private
  variable
    i j k : ℕ
    T W′ v w : Dom _
    Γ Δ : Context
    a b A B : Tm _

-- The PER code determines the additional observations at a type.
record Observations (s : Sort) : Set₁ where
  constructor observe
  field
    typeShape : Context → Tm s → Set
    termShape : Context → Tm s → Tm s → Dom s → Set

open Observations

record GluedTy {s : Sort} (obs : Observations s) (T : Dom s) (Γ : Context) (A : Tm s) : Set where
  constructor glueTy
  field
    formed : Γ ⊢ A
    quoteType : TypeAt Γ A T
    typeData : typeShape obs Γ A

record GluedTm {s : Sort} (obs : Observations s) (T : Dom s) (Γ : Context) (a A : Tm s) (v : Dom s) : Set where
  constructor glueTm
  field
    typed : Γ ⊢ a ∷ A
    gluedType : GluedTy obs T Γ A
    termReadback : NormalAt Γ a A (↓ v ∷ T)
    termData : termShape obs Γ a A v

-- When the producer returns, expose its argument for a continuation.
-- A stuck producer already has a neutral readback at Free.
data Delivered (obs : Observations val) (T : Value) (j : ℕ)
               (Γ : Context) (b : Comp) : Computation → Set where
  yielded : ∀ {a D x} → Γ ⊢ b ≡ⱼ Ret j a ∷ Free j D →
    GluedTm obs T Γ a D x → Delivered obs T j Γ b (VRet x)
  pending : ∀ {n X} → Delivered obs T j Γ b (↑ n ∷ X)

-- Only a quotation exposes an object. A neutral code stays neutral
-- even after its producer has returned.
data CodeView (obs : Observations obj) (T : Object)
              (Γ : Context) (b : Val) : Value → Set where
  quotedBody : ∀ {a D x} → Γ ⊢ b ≡ⱼ Quote a ∷ LiftT D →
    GluedTm obs T Γ a D x → CodeView obs T Γ b (VQuote x)
  neutralCode : ∀ {n X} → CodeView obs T Γ b (↑ n ∷ X)

module Interpret (i : ℕ)
  (lower : ∀ {j s} {v w : Dom s} → j <′ i → v ~ w ∈ ⟦Univ⟧ (univ j) → Observations s) where

  interpret : ∀ {s} {T W′ : Dom s} → T ~ W′ ∈ ⟦Univ⟧ (univ i) → Observations s
  interpret PERUnivNat = observe (λ _ _ → ⊤) (λ Γ a _ v → NatReal Γ a v)
  interpret PERUnivSig₀ = observe (λ _ _ → ⊤) (λ _ _ _ _ → ⊤)
  -- Test projections at every weakening and every equal representative.
  -- The view supplies exactly the types used for η readback.
  interpret (PERUnivSig₁ {A = T} dom) = observe
    (λ Γ A → ∀ {Δ k} → Wk Δ k Γ → Σ[ D ∈ Entry _ ]
      (Δ ⊢ A [ drop k ]ₑ ≡ⱼ Sig₁ D) × GluedTy (interpret dom) T Δ D)
    (λ Γ a A v → ∀ {Δ k b} → Wk Δ k Γ → Δ ⊢ a [ drop k ]ₑ ≡ⱼ b ∷ A [ drop k ]ₑ →
      Σ[ D ∈ Entry _ ] Σ[ x ∈ Bound _ ] (Δ ⊢ A [ drop k ]ₑ ≡ⱼ Sig₁ D) ×
        Split v x nothing × GluedTm (interpret dom) T Δ (Fst b) D x)
  interpret (PERUnivId _ _ _ _) = observe (λ _ _ → ⊤) (λ _ _ _ _ → ⊤)
  interpret (PERUnivLift {A = T} dom) = observe
    (λ _ _ → ⊤)
    (λ Γ a A v → ∀ {Δ k b} → Wk Δ k Γ → Δ ⊢ a [ drop k ]ₑ ≡ⱼ b ∷ A [ drop k ]ₑ →
      CodeView (interpret dom) T Δ b v)
  interpret (PERU {A = T} dom) = observe
    (λ Γ A → ∀ {Δ k} → Wk Δ k Γ → Σ[ D ∈ Comp ]
      (Δ ⊢ A [ drop k ]ₑ ≡ⱼ U D) × GluedTy (interpret dom) T Δ D)
    (λ Γ a A v → ∀ {Δ k b} → Wk Δ k Γ → Δ ⊢ a [ drop k ]ₑ ≡ⱼ b ∷ A [ drop k ]ₑ →
      Σ[ D ∈ Comp ] Σ[ x ∈ Computation ] (Δ ⊢ A [ drop k ]ₑ ≡ⱼ U D) ×
        Forced v x × GluedTm (interpret dom) T Δ (Force b) D x)
  interpret (PERF {A = T} {k = j} dom) = observe
    (λ _ _ → ⊤)
    (λ Γ a A v → ∀ {Δ k b} → Wk Δ k Γ → Δ ⊢ a [ drop k ]ₑ ≡ⱼ b ∷ A [ drop k ]ₑ →
      Delivered (interpret dom) T j Δ b v)
  interpret (PERUnivSigma {A = T} dom cod) = observe
    (λ Γ A → ∀ {Δ k} → Wk Δ k Γ → Σ[ D ∈ Entry _ ] Σ[ C ∈ Entry _ ]
      (Δ ⊢ A [ drop k ]ₑ ≡ⱼ Sigma D C) × GluedTy (interpret dom) T Δ D ×
      (∀ {Ξ n a w} → Wk Ξ n Δ → (h : w ~ w ∈ᵣ At.El (univ i) dom) →
        GluedTm (interpret dom) T Ξ a (D [ drop n ]ₑ) w →
        GluedTy (interpret (result (cod h))) (left (cod h)) Ξ (C [ drop n ◀ a ]ₑ)))
    (λ Γ a A v → ∀ {Δ k b} → Wk Δ k Γ → Δ ⊢ a [ drop k ]ₑ ≡ⱼ b ∷ A [ drop k ]ₑ →
      Σ[ D ∈ Entry _ ] Σ[ C ∈ Entry _ ] Σ[ x ∈ Bound _ ] Σ[ y ∈ Bound _ ]
        (Δ ⊢ A [ drop k ]ₑ ≡ⱼ Sigma D C) × Split v x (just y) × Σ[ h ∈ x ~ x ∈ᵣ At.El (univ i) dom ]
        GluedTm (interpret dom) T Δ (Fst b) D x ×
        GluedTm (interpret (result (cod h))) (left (cod h)) Δ (Snd b) (C [ idₛ ◀ Fst b ]ₑ) y)
  interpret (PERUnivNe _) = observe (λ _ _ → ⊤) (λ _ _ _ _ → ⊤)
  interpret (PERUnivUniv {j = j} lt) = observe (λ _ _ → ⊤) λ Γ a A v →
    Σ[ p ∈ v ~ v ∈ ⟦Univ⟧ (univ j) ] GluedTy (lower lt p) v Γ a
  interpret (PERUnivPi {A = T} {π = π} dom cod) = observe
    (λ Γ A → ∀ {Δ k} → Wk Δ k Γ → Σ[ D ∈ Src π ] Σ[ C ∈ Dst π ]
      (Δ ⊢ A [ drop k ]ₑ ≡ⱼ Pi π D C) × GluedTy (interpret dom) T Δ D ×
      (∀ {Ξ n a w} → Wk Ξ n Δ → (h : w ~ w ∈ᵣ At.El (univ i) dom) →
        GluedTm (interpret dom) T Ξ a (D [ drop n ]ₑ) w →
        GluedTy (interpret (result (cod h))) (left (cod h)) Ξ (C [ drop n ◀ a ]ₑ)))
    (λ Γ f A v → ∀ {Δ k D C B g a w} → Wk Δ k Γ → (h : w ~ w ∈ᵣ At.El (univ i) dom) →
      Δ ⊢ A [ drop k ]ₑ ≡ⱼ Pi π D C → Δ ⊢ f [ drop k ]ₑ ≡ⱼ g ∷ A [ drop k ]ₑ →
      GluedTm (interpret dom) T Δ a D w → GluedTy (interpret (result (cod h))) (left (cod h)) Δ B →
      Δ ⊢ C [ idₛ ◀ a ]ₑ ≡ⱼ B →
      Σ[ b ∈ Res π ] App⟨ v ∣ w ⟩⇝ b × GluedTm (interpret (result (cod h))) (left (cod h)) Δ (g ∙[ π ] a) B b)

private
  lower : ∀ i {j s} {v w : Dom s} → j <′ i → v ~ w ∈ ⟦Univ⟧ (univ j) → Observations s
  lower (suc i) <′-base = Interpret.interpret i (lower i)
  lower (suc i) (<′-step lt) = lower i lt

gluing : ∀ {u s} {T : Dom s} {W′} → T ~ W′ ∈ ⟦Univ⟧ u → Observations s
gluing {univ i} = Interpret.interpret i (lower i)

lowerGluing : (lt : j <′ i) (p : v ~ w ∈ ⟦Univ⟧ (univ j)) → lower i lt p ≡ gluing p
lowerGluing <′-base p = refl
lowerGluing (<′-step lt) p = lowerGluing lt p

RealTy : ∀ {u s} {T : Dom s} {W′} → T ~ W′ ∈ ⟦Univ⟧ u → Context → Tm s → Set
RealTy {T = T} p = GluedTy (gluing p) T

RealTm : ∀ {u s} {T : Dom s} {W′} → T ~ W′ ∈ ⟦Univ⟧ u → Context → Tm s → Tm s → Dom s → Set
RealTm {T = T} p = GluedTm (gluing p) T

fromLower : (lt : j <′ i) (p : v ~ w ∈ ⟦Univ⟧ (univ j)) → GluedTy (lower i lt p) v Γ A → RealTy p Γ A
fromLower lt p rewrite lowerGluing lt p = Function.id

toLower : (lt : j <′ i) (p : v ~ w ∈ ⟦Univ⟧ (univ j)) → RealTy p Γ A → GluedTy (lower i lt p) v Γ A
toLower lt p rewrite lowerGluing lt p = Function.id
