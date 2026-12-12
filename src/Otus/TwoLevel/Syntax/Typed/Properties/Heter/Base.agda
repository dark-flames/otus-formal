{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Heter.Base where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Presupposition
open import Otus.TwoLevel.Syntax.Typed.Properties.Utils
open import Otus.TwoLevel.Syntax.Typed.Properties.Context

private
  variable
    Γ : Context
    A B a b : Tm _

-- Heterogeneous term equality
infix 6 _⊢_∷_≡ⱼ_∷_
data _⊢_∷_≡ⱼ_∷_ : ∀ {s} → Context → Tm s → Tm s → Tm s → Tm s → Set where
    HTmEqₗ : Γ ⊢ A ≡ⱼ B → Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ∷ A ≡ⱼ b ∷ B
    HTmEqᵣ : Γ ⊢ A ≡ⱼ B → Γ ⊢ a ≡ⱼ b ∷ B → Γ ⊢ a ∷ A ≡ⱼ b ∷ B
