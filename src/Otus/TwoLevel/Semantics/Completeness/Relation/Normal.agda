{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Relation.Normal where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.PER

open Relation
open Level using (Level; 0ℓ)
open PropositionalEq
open Product

PERNf : ∀ {s} → Rel (Normal s) 0ℓ
PERNf {s} = λ { p₁ p₂ → (x : ℕ) → Σ[ a ∈ Tm s ] ⌈ p₁ ⌉ x ≡ᵣ a × ⌈ p₂ ⌉ x ≡ᵣ a }

open IsPartialEquivalence {{...}}

instance
  perNf : ∀ {s} → IsPartialEquivalence (PERNf {s})
  sym {{ perNf }} p = λ { n → (
      let res , quoteL , quoteR = p n
      in res , quoteR , quoteL
    ) }
  trans {{ perNf }} p q = λ { n → (
      let
        resP , quoteP₁ , quoteP₂ = p n
        resQ , quoteQ₁ , quoteQ₂ = q n
        resEq = quoteCong refl refl quoteQ₁ quoteP₂
      in resP , quoteP₁ , quoteNfConv resEq quoteQ₂
    )}

Nf : ∀ {s} → PER (Normal s) 0ℓ
Nf = record {rel = PERNf ; isPER = perNf}
