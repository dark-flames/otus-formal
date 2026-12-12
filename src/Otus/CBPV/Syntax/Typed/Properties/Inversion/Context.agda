{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Syntax.Typed.Properties.Inversion.Context where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped
open import Otus.CBPV.Syntax.Typed.Base
open import Otus.CBPV.Syntax.Typed.Properties.Context
open import Otus.CBPV.Syntax.Typed.Properties.Inversion.Base
open import Otus.CBPV.Syntax.Typed.Properties.Presupposition

open Product

record CtxExtInversion ( Γ : Context ) : Set where
  constructor ctxExtInv
  field
    Γ' : Context
    A : Tm _
    Γ'⊢A : Γ' ⊢ A
    ⊢Γ≡Γ'◁A : ⊢ Γ ≡ⱼ Γ' ◁ A

private
  variable
    Γ Δ : Context
    A B : Tm _

ctxEqExtInversion : ⊢ Γ ◁ A ≡ⱼ Δ ◁ B →  ⊢ Γ ≡ⱼ Δ × Γ ⊢ A ≡ⱼ B
ctxEqExtInversion (CEqRefl ⊢Γ◁A) = let
    ⊢Γ , Γ⊢A = ctxExtInversion ⊢Γ◁A
  in CEqRefl ⊢Γ , tyEqRefl Γ⊢A
ctxEqExtInversion (CEqExt ⊢Γ≡Δ _ _ Γ⊢A≡B) = ⊢Γ≡Δ , Γ⊢A≡B
