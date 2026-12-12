{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Reason where

open import Otus.TwoLevel.Syntax.Typed.Reason.Base public
import Otus.TwoLevel.Syntax.Typed.Reason.Eq as Eq
open import Otus.TwoLevel.Syntax.Typed.Properties.Reason.Subst public
open import Otus.TwoLevel.Syntax.Typed.Properties.Reason.Term public
open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Presupposition
open import Otus.TwoLevel.Syntax.Typed.Properties.Heter.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Heter.Rules

private
  variable
    s : Sort
    Γ Δ : Context
    γ γ₁ γ₂ γ₃ δ : Substitution
    A B C a b c : Tm _

module TyEqReason = Eq.TyEqReason _⊢_≡ⱼ_ tyEqSym tyEqTrans
module TmEqReason = Eq.TmEqReason _⊢_≡ⱼ_∷_ TmEqSym TmEqTrans

module TmHEqReason where

  infix 1 _⊢begin-heq_ _⊢begin-heqₗ_ _⊢begin-heqᵣ_

  _⊢begin-heq_ : (Γ : Context) → Γ ⊢ a ∷ A ≡ⱼ b ∷ B → Γ ⊢ a ∷ A ≡ⱼ b ∷ B
  Γ ⊢begin-heq Γ⊢a∷A≡b∷B = Γ⊢a∷A≡b∷B

  _⊢begin-heqₗ_ : (Γ : Context) → Γ ⊢ a ∷ A ≡ⱼ b ∷ B → Γ ⊢ a ≡ⱼ b ∷ A
  Γ ⊢begin-heqₗ Γ⊢a∷A≡b∷B = hTmEqWeakenₗ Γ⊢a∷A≡b∷B

  _⊢begin-heqᵣ_ : (Γ : Context) → Γ ⊢ a ∷ A ≡ⱼ b ∷ B → Γ ⊢ a ≡ⱼ b ∷ B
  Γ ⊢begin-heqᵣ Γ⊢a∷A≡b∷B = hTmEqWeakenᵣ Γ⊢a∷A≡b∷B

  infixr 2 homo-step-≡-⟩ homo-step-≡-⟨
  infixr 2 heter-step-≡-∣ heter-stepₗ-≡-⟩ heter-stepₗ-≡-⟨ heter-stepᵣ-≡-⟩ heter-stepᵣ-≡-⟨
  infixr 2 conv-step-≡-⟩ conv-step-≡-⟨

  homo-step-≡-⟩ : (a B : Tm s) → Γ ⊢ a ≡ⱼ b ∷ B → Γ ⊢ b ∷ B ≡ⱼ c ∷ C → Γ ⊢ a ∷ B ≡ⱼ c ∷ C
  homo-step-≡-⟩ _ _ Γ⊢a≡b∷B Γ⊢b∷B≡c∷C = hTmEqHomoTransₗ Γ⊢a≡b∷B Γ⊢b∷B≡c∷C
  homo-step-≡-⟨ : (a B : Tm s) → Γ ⊢ b ≡ⱼ a ∷ B → Γ ⊢ b ∷ B ≡ⱼ c ∷ C → Γ ⊢ a ∷ B ≡ⱼ c ∷ C
  homo-step-≡-⟨ _ _ Γ⊢b≡a∷B Γ⊢b∷B≡c∷C = hTmEqHomoTransₗ (TmEqSym Γ⊢b≡a∷B) Γ⊢b∷B≡c∷C

  heter-step-≡-∣ : (a A : Tm s) → Γ ⊢ a ∷ A ≡ⱼ b ∷ B → Γ ⊢ a ∷ A ≡ⱼ b ∷ B
  heter-step-≡-∣ _ _ Γ⊢a∷A≡b∷B = Γ⊢a∷A≡b∷B
  -- by heter
  heter-stepₗ-≡-⟩ : (a A : Tm s) → Γ ⊢ a ∷ A ≡ⱼ b ∷ B → Γ ⊢ b ∷ B ≡ⱼ c ∷ C → Γ ⊢ a ∷ A ≡ⱼ c ∷ C
  heter-stepₗ-≡-⟩ _ _ Γ⊢a∷A≡b∷B Γ⊢b∷B≡c∷C = hTmEqTrans Γ⊢a∷A≡b∷B Γ⊢b∷B≡c∷C

  heter-stepₗ-≡-⟨ : (a A : Tm s) → Γ ⊢ b ∷ B ≡ⱼ a ∷ A → Γ ⊢ b ∷ B ≡ⱼ c ∷ C → Γ ⊢ a ∷ A ≡ⱼ c ∷ C
  heter-stepₗ-≡-⟨ _ _ Γ⊢b∷B≡a∷A Γ⊢b∷B≡c∷C = hTmEqTrans (hTmEqSym Γ⊢b∷B≡a∷A) Γ⊢b∷B≡c∷C

  heter-stepᵣ-≡-⟩ : (a A : Tm s) → Γ ⊢ a ∷ A ≡ⱼ b ∷ B → Γ ⊢ b ∷ B ≡ⱼ c ∷ C → Γ ⊢ a ∷ B ≡ⱼ c ∷ C
  heter-stepᵣ-≡-⟩ _ _ Γ⊢a∷A≡b∷B Γ⊢b∷B≡c∷C = hTmEqTransᵣ Γ⊢a∷A≡b∷B Γ⊢b∷B≡c∷C

  heter-stepᵣ-≡-⟨ : (a A : Tm s) → Γ ⊢ b ∷ B ≡ⱼ a ∷ A → Γ ⊢ b ∷ B ≡ⱼ c ∷ C → Γ ⊢ a ∷ B ≡ⱼ c ∷ C
  heter-stepᵣ-≡-⟨ _ _ Γ⊢b∷B≡a∷A Γ⊢b∷B≡c∷C = hTmEqTransᵣ (hTmEqSym Γ⊢b∷B≡a∷A) Γ⊢b∷B≡c∷C

  conv-step-≡-⟩ : (a A : Tm s) → Γ ⊢ A ≡ⱼ C → Γ ⊢ a ∷ C ≡ⱼ b ∷ B → Γ ⊢ a ∷ A ≡ⱼ b ∷ B
  conv-step-≡-⟩ _ _ Γ⊢A≡C Γ⊢a∷C≡b∷B = hTmEqConvₗ (tyEqSym Γ⊢A≡C) Γ⊢a∷C≡b∷B

  conv-step-≡-⟨ : (a A : Tm s) → Γ ⊢ C ≡ⱼ A → Γ ⊢ a ∷ C ≡ⱼ b ∷ B → Γ ⊢ a ∷ A ≡ⱼ b ∷ B
  conv-step-≡-⟨ _ _ Γ⊢C≡A Γ⊢a∷C≡b∷B = hTmEqConvₗ Γ⊢C≡A Γ⊢a∷C≡b∷B

  syntax homo-step-≡-⟩ x X x≡y y≡z     = x ∷ X heq-≡⟨ x≡y ⟩ y≡z
  syntax homo-step-≡-⟨ x X y≡x y≡z     = x ∷ X heq-≡⟨ y≡x ⟨ y≡z
  syntax heter-step-≡-∣ x X x≡y        = x ∷ X heq-≡⟨⟩ x≡y
  syntax heter-stepₗ-≡-⟩ x X x≡y y≡z   = x ∷ X heq-≡⟨∣ x≡y ∙⟩ y≡z
  syntax heter-stepₗ-≡-⟨ x X y≡x y≡z   = x ∷ X heq-≡⟨∣ y≡x ∙⟨ y≡z
  syntax heter-stepᵣ-≡-⟩ x X x≡y y≡z   = x ∷ X heq-≡⟨∙ x≡y ∣⟩ y≡z
  syntax heter-stepᵣ-≡-⟨ x X y≡x y≡z   = x ∷ X heq-≡⟨∙ y≡x ∣⟨ y≡z
  syntax conv-step-≡-⟩ x X X≡Y x≡z     = x ∷ X heq-≡⟨∷ X≡Y ∷⟩ x≡z
  syntax conv-step-≡-⟨ x X Y≡X x≡z     = x ∷ X heq-≡⟨∷ Y≡X ∷⟨ x≡z

  infixr 3 heter-step-≡-⟩-∎ heter-step-≡-⟨-∎
  infixr 3 homo-step-≡-⟩-∎ homo-step-≡-⟨-∎
  infixr 3 conv-step-≡-⟩-A∎ conv-step-≡-⟨-A∎ conv-step-≡-⟩-B∎ conv-step-≡-⟨-B∎

  homo-step-≡-⟩-∎ : (a b A B : Tm s) → Γ ⊢ A → Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ∷ A ≡ⱼ b ∷ A
  homo-step-≡-⟩-∎ _ _ _ _ = hTmEqFund

  homo-step-≡-⟨-∎ : (a b A B : Tm s) → Γ ⊢ A → Γ ⊢ b ≡ⱼ a ∷ A → Γ ⊢ a ∷ A ≡ⱼ b ∷ A
  homo-step-≡-⟨-∎ _ _ _ _ = hTmEqFund'

  heter-step-≡-⟩-∎ : (a b A B : Tm s) → Γ ⊢ a ∷ A ≡ⱼ b ∷ B → Γ ⊢ a ∷ A ≡ⱼ b ∷ B
  heter-step-≡-⟩-∎ _ _ _ _ Γ⊢a∷A≡b∷B = Γ⊢a∷A≡b∷B

  heter-step-≡-⟨-∎ : (a b A B : Tm s) → Γ ⊢ b ∷ B ≡ⱼ a ∷ A → Γ ⊢ a ∷ A ≡ⱼ b ∷ B
  heter-step-≡-⟨-∎ _ _ _ _ Γ⊢b∷B≡a∷A = hTmEqSym Γ⊢b∷B≡a∷A

  conv-step-≡-⟩-A∎ : (a A B : Tm s) → Γ ⊢ a ∷ A → Γ ⊢ A ≡ⱼ B → Γ ⊢ a ∷ A ≡ⱼ a ∷ B
  conv-step-≡-⟩-A∎ _ _ _ = hTmEqFundTyₗ

  conv-step-≡-⟩-B∎ : (a A B : Tm s) → Γ ⊢ a ∷ B → Γ ⊢ A ≡ⱼ B → Γ ⊢ a ∷ A ≡ⱼ a ∷ B
  conv-step-≡-⟩-B∎ _ _ _ = hTmEqFundTyᵣ

  conv-step-≡-⟨-A∎ : (a A B : Tm s) → Γ ⊢ a ∷ A → Γ ⊢ B ≡ⱼ A → Γ ⊢ a ∷ A ≡ⱼ a ∷ B
  conv-step-≡-⟨-A∎ _ _ _ = hTmEqFundTyₗ'

  conv-step-≡-⟨-B∎ : (a A B : Tm s) → Γ ⊢ a ∷ B → Γ ⊢ B ≡ⱼ A → Γ ⊢ a ∷ A ≡ⱼ a ∷ B
  conv-step-≡-⟨-B∎ _ _ _ = hTmEqFundTyᵣ'

  syntax homo-step-≡-⟩-∎  x y X Y j x≡y   = x ∷ X heq-≡⟨ x≡y ⟩∣ j ∣ y ∷ Y ∎
  syntax homo-step-≡-⟨-∎  x y X Y j y≡x   = x ∷ X heq-≡⟨ y≡x ⟨∣ j ∣ y ∷ Y ∎
  syntax heter-step-≡-⟩-∎ x y X Y x≡y     = x ∷ X heq-≡⟨ x≡y ⟩∣ y ∷ Y ∎
  syntax heter-step-≡-⟨-∎ x y X Y y≡x     = x ∷ X heq-≡⟨ y≡x ⟨∣ y ∷ Y ∎
  syntax conv-step-≡-⟩-A∎  x X Y jX X≡Y     = x ∷ X heq-≡⟨∷ X≡Y ∷⟩∣ jX ⟨∎∷ Y
  syntax conv-step-≡-⟨-A∎  x X Y jX Y≡X     = x ∷ X heq-≡⟨∷ Y≡X ∷⟨∣ jX ⟨∎∷ Y
  syntax conv-step-≡-⟩-B∎  x X Y jY X≡Y     = x ∷ X heq-≡⟨∷ X≡Y ∷⟩∣ jY ⟩∎∷ Y
  syntax conv-step-≡-⟨-B∎  x X Y jY Y≡X     = x ∷ X heq-≡⟨∷ Y≡X ∷⟨∣ jY ⟩∎∷ Y

module SbEqReason where
  infix 1 _⊢begin-sb_

  _⊢begin-sb_ : (Γ : Context) → Γ ⊢ γ₁ ≡ⱼ  γ₂ ⇒ Δ → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
  Γ ⊢begin-sb aRb = aRb

  infixr 2 sb-step-≡-⟩  sb-step-≡-∣ sb-step-≡-⟨

  sb-step-≡-⟩ : (γ₁ : Substitution) → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Γ ⊢ γ₂ ≡ⱼ γ₃ ⇒ Δ → Γ ⊢ γ₁ ≡ⱼ γ₃ ⇒ Δ
  sb-step-≡-⟩ _ = SbEqTrans

  sb-step-≡-∣ : (γ₁ : Substitution) → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ →  Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
  sb-step-≡-∣ _ aRb = aRb

  sb-step-≡-⟨ : (γ₁ : Substitution) → Γ ⊢ γ₂ ≡ⱼ γ₁ ⇒ Δ → Γ ⊢ γ₂ ≡ⱼ γ₃ ⇒ Δ → Γ ⊢ γ₁ ≡ⱼ γ₃ ⇒ Δ
  sb-step-≡-⟨ _ bRa bRc = SbEqTrans (SbEqSym bRa) bRc

  syntax sb-step-≡-⟩ x xRy yRz  = x sb-≡⟨ xRy ⟩ yRz
  syntax sb-step-≡-∣ x xRy      = x sb-≡⟨⟩ xRy
  syntax sb-step-≡-⟨ x yRx yRz  = x sb-≡⟨ yRx ⟨ yRz

  infix 3 sb-step-≡-⟨-∎ sb-step-≡-⟩-∎

  sb-step-≡-⟨-∎ : ∀ {Γ} → (γ₁ γ₂ : Substitution) → (Δ : Context) → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
  sb-step-≡-⟨-∎ _ _ _ aRb = aRb

  sb-step-≡-⟩-∎ : ∀ {Γ} → (γ₁ γ₂ : Substitution) → (Δ : Context) → Γ ⊢ γ₂ ≡ⱼ γ₁ ⇒ Δ → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
  sb-step-≡-⟩-∎ _ _ _ bRa = SbEqSym bRa

  syntax sb-step-≡-⟨-∎ x y Δ xRy = x sb-≡⟨ xRy ⟩∣ y ∎⇒ Δ
  syntax sb-step-≡-⟩-∎ x y Δ yRx = x sb-≡⟨ yRx ⟨∣ y ∎⇒ Δ
