{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Reason.Eq where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped hiding (_∘_; lsuc)

module TyEqReason
  (_⊢_≡ⱼ_ : ∀ {s} → Context → Tm s → Tm s → Set)
  (sym : ∀ {s Γ} {A B : Tm s} → Γ ⊢ A ≡ⱼ B → Γ ⊢ B ≡ⱼ A)
  (trans : ∀ {s Γ} {A B C : Tm s} → Γ ⊢ A ≡ⱼ B  → Γ ⊢ B ≡ⱼ C → Γ ⊢ A ≡ⱼ C)
  where
  infix 1 _⊢begin-ty_

  private
    variable
      s : Sort
      Γ : Context
      A B C : Tm s

  _⊢begin-ty_ : (Γ : Context) →  Γ ⊢ A ≡ⱼ B  → Γ ⊢ A ≡ⱼ B
  Γ ⊢begin-ty aRb = aRb

  infixr 2 ty-step-≡-⟩  ty-step-≡-∣ ty-step-≡-⟨

  ty-step-≡-⟩ : (A : Tm s) → Γ ⊢ A ≡ⱼ B  → Γ ⊢ B ≡ⱼ C → Γ ⊢ A ≡ⱼ C
  ty-step-≡-⟩ _ = trans

  ty-step-≡-∣ : (A : Tm s) → Γ ⊢ A ≡ⱼ B → Γ ⊢ A ≡ⱼ B
  ty-step-≡-∣ _ aRb = aRb

  ty-step-≡-⟨ : (A : Tm s) → Γ ⊢ B ≡ⱼ A → Γ ⊢ B ≡ⱼ C → Γ ⊢ A ≡ⱼ C
  ty-step-≡-⟨ _ bRa bRc = trans (sym bRa) bRc

  syntax ty-step-≡-⟩ x xRy yRz  = x ty-≡⟨ xRy ⟩ yRz
  syntax ty-step-≡-∣ x xRy      = x ty-≡⟨⟩ xRy
  syntax ty-step-≡-⟨ x yRx yRz  = x ty-≡⟨ yRx ⟨ yRz

  infix 3 ty-step-≡-⟨-∎ ty-step-≡-⟩-∎

  ty-step-≡-⟨-∎ : ∀ {Γ} → (A B : Tm s) → Γ ⊢ A ≡ⱼ B → Γ ⊢ A ≡ⱼ B
  ty-step-≡-⟨-∎ _ _ aRb = aRb

  ty-step-≡-⟩-∎ : ∀ {Γ} → (A B : Tm s) → Γ ⊢ B ≡ⱼ A → Γ ⊢ A ≡ⱼ B
  ty-step-≡-⟩-∎ _ _ bRa = sym bRa

  syntax ty-step-≡-⟨-∎ x y xRy = x ty-≡⟨ xRy ⟩∣ y ∎
  syntax ty-step-≡-⟩-∎ x y yRx = x ty-≡⟨ yRx ⟨∣ y ∎

module TmEqReason
  (_⊢_≡ⱼ_∷_ : ∀ {s} → Context → Tm s → Tm s → Tm s → Set)
  (sym : ∀ {s Γ} {A a b : Tm s} →  Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ b ≡ⱼ a ∷ A)
  (trans : ∀ {s Γ} {A a b c : Tm s} → Γ ⊢ a ≡ⱼ b ∷ A  → Γ ⊢ b ≡ⱼ c ∷ A → Γ ⊢ a ≡ⱼ c ∷ A)
  where
  infix 1 _⊢begin-tm_

  private
    variable
      s : Sort
      Γ : Context
      A : Tm s
      a b c : Tm s

  _⊢begin-tm_ : (Γ : Context) →  Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ≡ⱼ b ∷ A
  Γ ⊢begin-tm aRb = aRb

  infixr 2 tm-step-≡-⟩  tm-step-≡-∣ tm-step-≡-⟨

  tm-step-≡-⟩ : (a : Tm s) → Γ ⊢ a ≡ⱼ b ∷ A  → Γ ⊢ b ≡ⱼ c ∷ A → Γ ⊢ a ≡ⱼ c ∷ A
  tm-step-≡-⟩ _ = trans

  tm-step-≡-∣ : (a : Tm s) → Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ≡ⱼ b ∷ A
  tm-step-≡-∣ _ aRb = aRb

  tm-step-≡-⟨ : (a : Tm s) → Γ ⊢ b ≡ⱼ a ∷ A → Γ ⊢ b ≡ⱼ c ∷ A → Γ ⊢ a ≡ⱼ c ∷ A
  tm-step-≡-⟨ _ bRa bRc = trans (sym bRa) bRc

  syntax tm-step-≡-⟩ x xRy yRz  = x tm-≡⟨ xRy ⟩ yRz
  syntax tm-step-≡-∣ x xRy      = x tm-≡⟨⟩ xRy
  syntax tm-step-≡-⟨ x yRx yRz  = x tm-≡⟨ yRx ⟨ yRz

  infix 3 tm-step-≡-⟨-∎ tm-step-≡-⟩-∎

  tm-step-≡-⟨-∎ : ∀ {Γ} → (a b : Tm s) → (A : Tm s) → Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ≡ⱼ b ∷ A
  tm-step-≡-⟨-∎ _ _ _ aRb = aRb

  tm-step-≡-⟩-∎ : ∀ {Γ} → (a b : Tm s) → (A : Tm s) → Γ ⊢ b ≡ⱼ a ∷ A → Γ ⊢ a ≡ⱼ b ∷ A
  tm-step-≡-⟩-∎ _ _ _ bRa = sym bRa

  syntax tm-step-≡-⟨-∎ x y A xRy = x tm-≡⟨ xRy ⟩∣ y ∎∷ A
  syntax tm-step-≡-⟩-∎ x y A yRx = x tm-≡⟨ yRx ⟨∣ y ∎∷ A
