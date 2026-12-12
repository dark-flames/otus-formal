{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Utils.Context where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Presupposition

private
  variable
    Γ : Context
    A B : Tm _

{-
- Properties independent of context conversion
-}

--- Context

ctxExt : Γ ⊢ A → ⊢ Γ ◁ A
ctxExt Γ⊢A = CExt (tyWfCtx Γ⊢A) Γ⊢A

ctxEqExt₂ : ⊢ Γ → Γ ⊢ A → Γ ⊢ B → Γ ⊢ A ≡ⱼ B → ⊢ Γ ◁ A ≡ⱼ Γ ◁ B
ctxEqExt₂ ⊢Γ Γ⊢A Γ⊢B Γ⊢A≡B = CEqExt (CEqRefl ⊢Γ) Γ⊢A Γ⊢B Γ⊢A≡B
