{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Heter.Term where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Heter.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Heter.Rules public
open import Otus.TwoLevel.Syntax.Typed.Properties.Core using (sbEqWf)

private
  variable
    Γ Δ : Context
    γ₁ γ₂ : Substitution
    a b A B : Tm _

hTmEqSubst : Δ ⊢ a ∷ A ≡ⱼ b ∷ B → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
    → Γ ⊢ a [ γ₁ ]ₑ ∷ A [ γ₁ ]ₑ ≡ⱼ b [ γ₂ ]ₑ ∷ B [ γ₂ ]ₑ
hTmEqSubst p eq = hTmEqSubstWith p (Product.proj₁ (sbEqWf eq)) eq

hTmEqSubst₂ : Δ ⊢ A → Δ ⊢ a ∷ A → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
    → Γ ⊢ a [ γ₁ ]ₑ ∷ A [ γ₁ ]ₑ ≡ⱼ a [ γ₂ ]ₑ ∷ A [ γ₂ ]ₑ
hTmEqSubst₂ ty a = hTmEqSubst (hTmEqRefl ty a)
