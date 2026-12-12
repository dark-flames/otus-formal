{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Presupposition.Inversion.Context where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Base
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Relation
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Stability
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Inversion.Base

open Product

record CtxExtInversion ( Γ : Context ) (ι : Stage) : Set where
  constructor ctxExtInv
  field
    Γ' : Context
    A : Entry ι
    Γ'⊢A : Γ' ⊢ A
    ⊢Γ≡Γ'◁A : ⊢ Γ ≡ⱼ Γ' ◁ A

private
  variable
    Γ Δ : Context
    A B : Tm _

ctxEqExtPrefix : ⊢ Γ ◁ A ≡ⱼ Δ ◁ B → ⊢ Γ ≡ⱼ Δ
ctxEqExtPrefix (CEqExt h _ _ _ _ _ _) = h

ctxEqExtInversion : ∀ {ι} {A B : Entry ι} → ⊢ Γ ◁ A ≡ⱼ Δ ◁ B →  ⊢ Γ ≡ⱼ Δ × Γ ⊢ A ≡ⱼ B
ctxEqExtInversion {ι = 𝕠} (CEqExt ⊢Γ≡Δ _ _ Γ⊢A≡B _ _ _) = ⊢Γ≡Δ , Γ⊢A≡B
ctxEqExtInversion {ι = 𝕞} (CEqExt ⊢Γ≡Δ _ _ Γ⊢A≡B _ _ _) = ⊢Γ≡Δ , Γ⊢A≡B
