{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Presupposition.Inversion.Base where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Base

open Product
open PropositionalEq

private
  variable
    u u₁ u₂ : Universe
    Γ Δ  : Context
    A B : Tm _
    a b : Tm _
    γ : Substitution

ctxExtInversion : ⊢ Γ ◁ A → ⊢ Γ × Γ ⊢ A
ctxExtInversion (CExt ⊢Γ Γ⊢A) = ⊢Γ , Γ⊢A

univOf : Γ ⊢ A ∷ Univ u → Universe
univOf {u = u} _ = u
