{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Relation.Env where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ

open Relation
open Level using (0ℓ)
open PropositionalEq
open Related

private
  variable
    Γ : Context
    A B C : Tm _
    ρ θ ξ : Env
    v w : Dom _

infix 4 TypeInterp
syntax TypeInterp ρ θ A B = ρ ∣ θ ⊨ A ≡ B

TypeInterp : ∀ {s} → Env → Env → Tm s → Tm s → Set
TypeInterp ρ θ A B = Related (⟦ A ⟧ ρ ⇝_) (⟦ B ⟧ θ ⇝_) TypeEq

interpSym : ρ ∣ θ ⊨ A ≡ B → θ ∣ ρ ⊨ B ≡ A
interpSym p = related (runᵣ p) (runₗ p) (typeSym (result p))

interpTrans : ∀ {s ρ θ ξ} {A B C : Tm s}
  → ρ ∣ θ ⊨ A ≡ B → θ ∣ ξ ⊨ B ≡ C → ρ ∣ ξ ⊨ A ≡ C
interpTrans p q with evalCong refl refl (runᵣ p) (runₗ q)
... | refl = related (runₗ p) (runᵣ q) (typeTrans (result p) (result q))

-- Coherence uses only evaluation at the common endpoint.
interpCoherentₗ : ∀ {θ′}
  → (p : ρ ∣ θ ⊨ A ≡ B) (q : ρ ∣ θ′ ⊨ A ≡ C) →
  v ~ w ∈ elements (result p) → v ~ w ∈ elements (result q)
interpCoherentₗ p q with evalCong refl refl (runₗ p) (runₗ q)
... | refl = elemCoherentₗ (result p) (result q)

interpCoherentᵣ : ∀ {ρ′}
  → (p : ρ ∣ θ ⊨ A ≡ B) (q : ρ′ ∣ θ ⊨ C ≡ B) →
  v ~ w ∈ elements (result p) → v ~ w ∈ elements (result q)
interpCoherentᵣ p q with evalCong refl refl (runᵣ p) (runᵣ q)
... | refl = elemCoherentᵣ (result p) (result q)

data PEREnv : Context → Rel Env 0ℓ where
  PEREnvEmpty : [] ~ [] ∈ᵣ PEREnv ε
  PEREnvExt : ∀ {Γ ρ θ ι} {A : Entry ι} {v w}
    → ρ ~ θ ∈ᵣ PEREnv Γ → (p : ρ ∣ θ ⊨ A ≡ A) → v ~ w ∈ elements (result p)
    → (ρ ++ v) ~ (θ ++ w) ∈ᵣ PEREnv (Γ ◁ A)

envSym : ∀ {Γ ρ θ} → ρ ~ θ ∈ᵣ PEREnv Γ → θ ~ ρ ∈ᵣ PEREnv Γ
envSym PEREnvEmpty = PEREnvEmpty
envSym (PEREnvExt env p eq) = PEREnvExt (envSym env) (interpSym p) (elemFlip (result p) eq)

envTrans : ∀ {Γ ρ θ ξ} → ρ ~ θ ∈ᵣ PEREnv Γ → θ ~ ξ ∈ᵣ PEREnv Γ → ρ ~ ξ ∈ᵣ PEREnv Γ
envTrans PEREnvEmpty PEREnvEmpty = PEREnvEmpty
envTrans (PEREnvExt {ι = 𝕠} env p eq) (PEREnvExt env′ q eq′) = let
    r = interpTrans p q
  in PEREnvExt (envTrans env env′) r (~-trans (elements (result r))
       (interpCoherentₗ p r eq) (interpCoherentᵣ q r eq′))
envTrans (PEREnvExt {ι = 𝕞} env p eq) (PEREnvExt env′ q eq′) = let
    r = interpTrans p q
  in PEREnvExt (envTrans env env′) r (~-trans (elements (result r))
       (interpCoherentₗ p r eq) (interpCoherentᵣ q r eq′))

⟦Ctx⟧ : Context → PER Env 0ℓ
⟦Ctx⟧ Γ = record { rel = PEREnv Γ ; isPER = record { sym = envSym ; trans = envTrans } }
