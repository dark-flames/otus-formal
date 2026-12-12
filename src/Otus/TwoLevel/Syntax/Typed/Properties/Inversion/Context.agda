{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Inversion.Context where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Context
open import Otus.TwoLevel.Syntax.Typed.Properties.Inversion.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Presupposition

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
ctxEqExtPrefix (CEqRefl h) = CEqRefl (proj₁ (ctxExtInversion h))
ctxEqExtPrefix (CEqExt h _ _ _) = h

ctxEqExtInversion : ∀ {ι} {A B : Entry ι} → ⊢ Γ ◁ A ≡ⱼ Δ ◁ B →  ⊢ Γ ≡ⱼ Δ × Γ ⊢ A ≡ⱼ B
ctxEqExtInversion {ι = 𝕠} (CEqRefl ⊢Γ◁A) = let
    ⊢Γ , Γ⊢A = ctxExtInversion ⊢Γ◁A
  in CEqRefl ⊢Γ , tyEqRefl Γ⊢A
ctxEqExtInversion {ι = 𝕠} (CEqExt ⊢Γ≡Δ _ _ Γ⊢A≡B) = ⊢Γ≡Δ , Γ⊢A≡B
ctxEqExtInversion {ι = 𝕞} (CEqRefl ⊢Γ◁A) = let
    ⊢Γ , Γ⊢A = ctxExtInversion ⊢Γ◁A
  in CEqRefl ⊢Γ , tyEqRefl Γ⊢A
ctxEqExtInversion {ι = 𝕞} (CEqExt ⊢Γ≡Δ _ _ Γ⊢A≡B) = ⊢Γ≡Δ , Γ⊢A≡B
