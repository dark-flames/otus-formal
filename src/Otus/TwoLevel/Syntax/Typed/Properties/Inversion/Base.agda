{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Inversion.Base where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base

open Product
open PropositionalEq

private
  variable
    l l₁ l₂ : Universe
    Γ Δ  : Context
    a b A B : Tm _
    γ : Substitution

ctxExtInversion : ⊢ Γ ◁ A → ⊢ Γ × Γ ⊢ A
ctxExtInversion (CExt ⊢Γ Γ⊢A) = ⊢Γ , Γ⊢A

univInversion : Γ ⊢ A ∷ Univ l → Universe
univInversion {l = l} _ = l
