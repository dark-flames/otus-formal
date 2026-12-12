{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Relation where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Semantics.Completeness.Relation.PER using (_~_∈_; _~_∈ᵣ_)
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Univ
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Soundness.Weakening
open import Otus.Semantics.Soundness.Nat

open Product
open PropositionalEq
open Unit
open Related
open Layer using (PERUnivSig₀; PERUnivSig₁; PERUnivSigma; PERUnivId; PERUnivNat; PERUnivUniv; PERUnivPi; PERUnivNe)

private
  variable
    i j k : ℕ
    T U v w : Value
    Γ Δ : Context
    a b A B : Term

-- The PER code determines the additional observations at a type.
record Observations : Set₁ where
  constructor observe
  field
    typeShape : Context → Type → Set
    termShape : Context → Term → Type → Value → Set

open Observations

record GluedTy (obs : Observations) (T : Value) (Γ : Context) (A : Type) : Set where
  constructor glueTy
  field
    formed : Γ ⊢ A
    quoteType : TypeAt Γ A T
    typeData : typeShape obs Γ A

record GluedTm (obs : Observations) (T : Value) (Γ : Context) (a A : Term) (v : Value) : Set where
  constructor glueTm
  field
    typed : Γ ⊢ a ∷ A
    gluedType : GluedTy obs T Γ A
    termReadback : NormalAt Γ a A (↓ v ∷ T)
    termData : termShape obs Γ a A v

module Interpret (i : ℕ)
  (lower : ∀ {j v w} → j <′ i → v ~ w ∈ ⟦Univ⟧ (univ j) → Observations) where

  interpret : T ~ U ∈ ⟦Univ⟧ (univ i) → Observations
  interpret (PERUnivId _ _ _ _) = observe (λ _ _ → ⊤) (λ _ _ _ _ → ⊤)
  interpret PERUnivSig₀ = observe (λ _ _ → ⊤) (λ _ _ _ _ → ⊤)
  -- Test projections at every weakening and every equal representative.
  -- The view supplies exactly the types used for η readback.
  interpret (PERUnivSig₁ {A = T} dom) = observe
    (λ Γ A → ∀ {Δ k} → Wk Δ k Γ → Σ[ D ∈ Type ]
      (Δ ⊢ A [ drop k ]ₑ ≡ⱼ Sig₁ D) × GluedTy (interpret dom) T Δ D)
    (λ Γ a A v → ∀ {Δ k b} → Wk Δ k Γ → Δ ⊢ a [ drop k ]ₑ ≡ⱼ b ∷ A [ drop k ]ₑ →
      Σ[ D ∈ Type ] Σ[ x ∈ Value ] (Δ ⊢ A [ drop k ]ₑ ≡ⱼ Sig₁ D) ×
        Split v x VTuple₀ × GluedTm (interpret dom) T Δ (Fst b) D x)
  interpret (PERUnivSigma {A = T} dom cod) = observe
    (λ Γ A → ∀ {Δ k} → Wk Δ k Γ → Σ[ D ∈ Type ] Σ[ C ∈ Type ]
      (Δ ⊢ A [ drop k ]ₑ ≡ⱼ Sigma D C) × GluedTy (interpret dom) T Δ D ×
      (∀ {Ξ n a w} → Wk Ξ n Δ → (h : w ~ w ∈ᵣ At.El (univ i) dom) →
        GluedTm (interpret dom) T Ξ a (D [ drop n ]ₑ) w →
        GluedTy (interpret (result (cod h))) (left (cod h)) Ξ (C [ drop n ◀ a ]ₑ)))
    (λ Γ a A v → ∀ {Δ k b} → Wk Δ k Γ → Δ ⊢ a [ drop k ]ₑ ≡ⱼ b ∷ A [ drop k ]ₑ →
      Σ[ D ∈ Type ] Σ[ C ∈ Type ] Σ[ x ∈ Value ] Σ[ y ∈ Value ]
        (Δ ⊢ A [ drop k ]ₑ ≡ⱼ Sigma D C) × Split v x y × Σ[ h ∈ x ~ x ∈ᵣ At.El (univ i) dom ]
        GluedTm (interpret dom) T Δ (Fst b) D x ×
        GluedTm (interpret (result (cod h))) (left (cod h)) Δ (Snd b) (C [ idₛ ◀ Fst b ]ₑ) y)
  interpret PERUnivNat = observe (λ _ _ → ⊤) (λ Γ a _ v → NatReal Γ a v)
  interpret (PERUnivNe _) = observe (λ _ _ → ⊤) (λ _ _ _ _ → ⊤)
  interpret (PERUnivUniv {j = j} lt) = observe (λ _ _ → ⊤) λ Γ a A v →
    Σ[ p ∈ v ~ v ∈ ⟦Univ⟧ (univ j) ] GluedTy (lower lt p) v Γ a
  interpret (PERUnivPi {A = T} dom cod) = observe
    (λ Γ A → ∀ {Δ k} → Wk Δ k Γ → Σ[ D ∈ Type ] Σ[ C ∈ Type ]
      (Δ ⊢ A [ drop k ]ₑ ≡ⱼ Pi D C) × GluedTy (interpret dom) T Δ D ×
      (∀ {Ξ n a w} → Wk Ξ n Δ → (h : w ~ w ∈ᵣ At.El (univ i) dom) →
        GluedTm (interpret dom) T Ξ a (D [ drop n ]ₑ) w →
        GluedTy (interpret (result (cod h))) (left (cod h)) Ξ (C [ drop n ◀ a ]ₑ)))
    (λ Γ f A v → ∀ {Δ k D C B g a w} → Wk Δ k Γ → (h : w ~ w ∈ᵣ At.El (univ i) dom) →
      Δ ⊢ A [ drop k ]ₑ ≡ⱼ Pi D C → Δ ⊢ f [ drop k ]ₑ ≡ⱼ g ∷ A [ drop k ]ₑ →
      GluedTm (interpret dom) T Δ a D w → GluedTy (interpret (result (cod h))) (left (cod h)) Δ B →
      Δ ⊢ C [ idₛ ◀ a ]ₑ ≡ⱼ B →
      Σ[ b ∈ Value ] App⟨ v ∣ w ⟩⇝ b × GluedTm (interpret (result (cod h))) (left (cod h)) Δ (g ∙ a) B b)

private
  lower : ∀ i {j v w} → j <′ i → v ~ w ∈ ⟦Univ⟧ (univ j) → Observations
  lower (suc i) <′-base = Interpret.interpret i (lower i)
  lower (suc i) (<′-step lt) = lower i lt

gluing : ∀ {u T U} → T ~ U ∈ ⟦Univ⟧ u → Observations
gluing {univ i} = Interpret.interpret i (lower i)

lowerGluing : (lt : j <′ i) (p : v ~ w ∈ ⟦Univ⟧ (univ j)) → lower i lt p ≡ gluing p
lowerGluing <′-base p = refl
lowerGluing (<′-step lt) p = lowerGluing lt p

RealTy : ∀ {u T U} → T ~ U ∈ ⟦Univ⟧ u → Context → Type → Set
RealTy {T = T} p = GluedTy (gluing p) T

RealTm : ∀ {u T U} → T ~ U ∈ ⟦Univ⟧ u → Context → Term → Type → Value → Set
RealTm {T = T} p = GluedTm (gluing p) T

fromLower : (lt : j <′ i) (p : v ~ w ∈ ⟦Univ⟧ (univ j)) → GluedTy (lower i lt p) v Γ A → RealTy p Γ A
fromLower lt p rewrite lowerGluing lt p = Function.id

toLower : (lt : j <′ i) (p : v ~ w ∈ ⟦Univ⟧ (univ j)) → RealTy p Γ A → GluedTy (lower i lt p) v Γ A
toLower lt p rewrite lowerGluing lt p = Function.id
