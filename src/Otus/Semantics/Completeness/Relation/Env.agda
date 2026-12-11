{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Relation.Env where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Completeness.Relation.Univ

open Relation
open Level using (0ℓ)
open PropositionalEq
open Related

private
  variable
    Γ : Context
    A B C : Type
    ρ θ ξ : Env
    v w : Value

TypeInterp : Env → Env → Type → Type → Set
TypeInterp ρ θ A B = Related (⟦ A ⟧ ρ ⇝_) (⟦ B ⟧ θ ⇝_) TypeEq

interpSym : TypeInterp ρ θ A B → TypeInterp θ ρ B A
interpSym p = related (runᵣ p) (runₗ p) (typeSym (result p))

interpTrans : TypeInterp ρ θ A B → TypeInterp θ ξ B C → TypeInterp ρ ξ A C
interpTrans p q with evalCong refl refl (runᵣ p) (runₗ q)
... | refl = related (runₗ p) (runᵣ q) (typeTrans (result p) (result q))

-- Coherence uses only evaluation at the common endpoint.
interpCoherentₗ : ∀ {θ′} → (p : TypeInterp ρ θ A B) (q : TypeInterp ρ θ′ A C) →
  v ~ w ∈ elements (result p) → v ~ w ∈ elements (result q)
interpCoherentₗ p q with evalCong refl refl (runₗ p) (runₗ q)
... | refl = elemCoherentₗ (result p) (result q)

interpCoherentᵣ : ∀ {ρ′} → (p : TypeInterp ρ θ A B) (q : TypeInterp ρ′ θ C B) →
  v ~ w ∈ elements (result p) → v ~ w ∈ elements (result q)
interpCoherentᵣ p q with evalCong refl refl (runᵣ p) (runᵣ q)
... | refl = elemCoherentᵣ (result p) (result q)

data PEREnv : Context → Rel Env 0ℓ where
  PEREnvEmpty : PEREnv ε [] []
  PEREnvExt : PEREnv Γ ρ θ → (p : TypeInterp ρ θ A A) → v ~ w ∈ elements (result p)
    → PEREnv (Γ ◁ A) (ρ ++ v) (θ ++ w)

envSym : PEREnv Γ ρ θ → PEREnv Γ θ ρ
envSym PEREnvEmpty = PEREnvEmpty
envSym (PEREnvExt env p eq) = PEREnvExt (envSym env) (interpSym p) (elemFlip (result p) eq)

envTrans : PEREnv Γ ρ θ → PEREnv Γ θ ξ → PEREnv Γ ρ ξ
envTrans PEREnvEmpty PEREnvEmpty = PEREnvEmpty
envTrans (PEREnvExt env p eq) (PEREnvExt env′ q eq′) = let
    r = interpTrans p q
  in PEREnvExt (envTrans env env′) r (~-trans (elements (result r))
       (interpCoherentₗ p r eq) (interpCoherentᵣ q r eq′))

⟦Ctx⟧ : Context → PER Env 0ℓ
⟦Ctx⟧ Γ = record { rel = PEREnv Γ ; isPER = record { sym = envSym ; trans = envTrans } }
