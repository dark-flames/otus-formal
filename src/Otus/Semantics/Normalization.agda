{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Normalization where

open import Otus.Utils
open import Otus.Syntax using (Context; Term; _⊢_; _⊢_∷_; tyEqRefl; tmEqRefl)
open import Otus.Semantics.Normal.Normalization
open import Otus.Semantics.Completeness using (completenessTy; completeness)
open import Data.Product using (∃!)

open Product
open PropositionalEq

private
  variable
    Γ : Context
    A a : Term

-- Completeness at reflexivity gives two runs on the same input.
-- Keep one run and use determinism to identify every other result.
normalizationTy : Γ ⊢ A → ∃! _≡_ (λ N → Γ ⊢ A ⇓ᵗʸ N)
normalizationTy Γ⊢A with completenessTy (tyEqRefl Γ⊢A)
... | N , (A⇓N , _) , _ = N , A⇓N , nbeTyDet A⇓N

normalization : Γ ⊢ a ∷ A → ∃! _≡_ (λ n → Γ ⊢ a ∷ A ⇓ n)
normalization Γ⊢a∷A with completeness (tmEqRefl Γ⊢a∷A)
... | n , (a⇓n , _) , _ = n , a⇓n , nbeDet a⇓n
