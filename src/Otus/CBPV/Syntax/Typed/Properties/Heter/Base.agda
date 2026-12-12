{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Syntax.Typed.Properties.Heter.Base where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped
open import Otus.CBPV.Syntax.Typed.Base
open import Otus.CBPV.Syntax.Typed.Properties.Presupposition
open import Otus.CBPV.Syntax.Typed.Properties.Utils
open import Otus.CBPV.Syntax.Typed.Properties.Context

private
  variable
    Γ : Context
    A B a b : Tm _

-- Heterogeneous term equality
infix 6 _⊢_∷_≡ⱼ_∷_
data _⊢_∷_≡ⱼ_∷_ : ∀ {s} → Context → Tm s → Tm s → Tm s → Tm s → Set where
    HTmEqₗ : Γ ⊢ A ≡ⱼ B → Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ∷ A ≡ⱼ b ∷ B
    HTmEqᵣ : Γ ⊢ A ≡ⱼ B → Γ ⊢ a ≡ⱼ b ∷ B → Γ ⊢ a ∷ A ≡ⱼ b ∷ B
