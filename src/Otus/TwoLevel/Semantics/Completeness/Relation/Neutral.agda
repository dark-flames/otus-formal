{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Relation.Neutral where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.PER

open Relation
open Level using (Level; 0ℓ)
open PropositionalEq
open Product

PERNe : ∀ {s} → Rel (Neutral s) 0ℓ
PERNe {s} = λ { n₁ n₂ → (x : ℕ) → Σ[ a ∈ Tm s ] ⌈ n₁ ⌉ⁿ x ≡ᵣ a × ⌈ n₂ ⌉ⁿ x ≡ᵣ a }

open IsPartialEquivalence {{...}}

instance
  perNe : ∀ {s} → IsPartialEquivalence (PERNe {s})
  sym {{ perNe }} p = λ { n → (
      let res , quoteL , quoteR = p n
      in res , quoteR , quoteL
    ) }
  trans {{ perNe }} p q = λ { n → (
      let
        resP , quoteP₁ , quoteP₂ = p n
        resQ , quoteQ₁ , quoteQ₂ = q n
        resEq = quoteNeCong refl refl quoteQ₁ quoteP₂
      in resP , quoteP₁ , quoteNeConv resEq quoteQ₂
    )}

Ne : ∀ {s} → PER (Neutral s) 0ℓ
Ne = record { rel = PERNe ; isPER = perNe }

varNe : ∀ {ι} x → NVar {ι} x ~ NVar x ∈ Ne
varNe x k = _ , RbNVar , RbNVar
