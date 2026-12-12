{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Reason.Term where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped hiding (_∘_)
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Utils
open import Otus.TwoLevel.Syntax.Typed.Properties.Context

open Product

private
  variable
    π : Arrow _ _
    s : Sort
    l l₁ l₂ : Universe
    x y : ℕ
    Γ Δ : Context
    γ : Substitution
    A B C : Tm _
    f a b c : Tm _

-- tactics

Tm-Varᶻ : Γ ⊢ A
    → Γ ◁ A ⊢ Var 0 ∷ A [ drop 1 ]ₑ
Tm-Varᶻ = TmVarᶻ

Tm-Varˢ : Γ ⊢ Var x ∷ A × Γ ⊢ B
    → Γ ◁ B ⊢ Var (suc x) ∷ A [ drop 1 ]ₑ
Tm-Varˢ = uncurry TmVarˢ

Tm-Var-ext : Γ ⊢ B → Γ ⊢ Var x ∷ A
    → Γ ◁ B ⊢ Var (suc x) ∷ A [ drop 1 ]ₑ
Tm-Var-ext Γ⊢B Γ⊢Var-x∷A = TmVarˢ Γ⊢Var-x∷A Γ⊢B

Tm-Lam : (Γ ⊢ A) × (Γ ◁ A ⊢ b ∷ B)
    → Γ ⊢ Lam π b ∷ Pi π A B
Tm-Lam (_ , body) = TmLam body

Tm-Lam-abs : Γ ⊢ A → Γ ◁ A ⊢ b ∷ B
    → Γ ⊢ Lam π b ∷ Pi π A B
Tm-Lam-abs _ = TmLam

Tm-Pi : Γ ⊢ A ∷ Univ l₁ × Γ ◁ A ⊢ B ∷ Univ l₂
    → Γ ⊢ Pi π A B ∷ Univ (l₁ ⊔ᵤ l₂)
Tm-Pi = uncurry TmPi

Tm-App : Γ ⊢ f ∷ Pi π A B × Γ ⊢ a ∷ A
    → Γ ⊢ f ∙[ π ] a ∷ B [ idₛ ◀ a ]ₑ
Tm-App = uncurry TmApp

Tm-App-on : Γ ⊢ a ∷ A → Γ ⊢ f ∷ Pi π A B
    → Γ ⊢ f ∙[ π ] a ∷ B [ idₛ ◀ a ]ₑ
Tm-App-on Γ⊢a∷A Γ⊢f∷PiAB = TmApp Γ⊢f∷PiAB Γ⊢a∷A

Tm-Subst : Δ ⊢ a ∷ A × Γ ⊢ γ ⇒ Δ
    → Γ ⊢ a [ γ ]ₑ ∷ A [ γ ]ₑ
Tm-Subst = uncurry TmSubst

Tm-Subst-by : Γ ⊢ γ ⇒ Δ → Δ ⊢ a ∷ A
    → Γ ⊢ a [ γ ]ₑ ∷ A [ γ ]ₑ
Tm-Subst-by Γ⊢γ⇒Δ Δ⊢a∷A = TmSubst Δ⊢a∷A Γ⊢γ⇒Δ

Tm-Subst-on : Δ ⊢ a ∷ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ a [ γ ]ₑ ∷ A [ γ ]ₑ
Tm-Subst-on = TmSubst

Tm-Univ : ⊢ Γ
    → Γ ⊢ Univ {s} l ∷ Univ (lsuc l)
Tm-Univ = TmUniv

Tm-TyConv : Γ ⊢ a ∷ A × Γ ⊢ A ≡ⱼ B
    → Γ ⊢ a ∷ B
Tm-TyConv = uncurry TmTyConv

Tm-TyConv-by : Γ ⊢ A ≡ⱼ B →  Γ ⊢ a ∷ A
    → Γ ⊢ a ∷ B
Tm-TyConv-by Γ⊢A≡B Γ⊢a∷A = tmTyConv Γ⊢a∷A Γ⊢A≡B

Tm-TyConv-by' : Γ ⊢ B ≡ⱼ A →  Γ ⊢ a ∷ A
    → Γ ⊢ a ∷ B
Tm-TyConv-by' Γ⊢B≡A Γ⊢a∷A = tmTyConv' Γ⊢a∷A Γ⊢B≡A

Tm-TyConv-on : Γ ⊢ a ∷ A → Γ ⊢ A ≡ⱼ B
    → Γ ⊢ a ∷ B
Tm-TyConv-on = TmTyConv

Tm-TyConv-on' : Γ ⊢ a ∷ A → Γ ⊢ B ≡ⱼ A
    → Γ ⊢ a ∷ B
Tm-TyConv-on' Γ⊢a∷A Γ⊢B≡A = tmTyConv' Γ⊢a∷A Γ⊢B≡A

Tm-Stability : ⊢ Γ ≡ⱼ Δ → Γ ⊢ a ∷ A
    → Δ ⊢ a ∷ A
Tm-Stability = tmStability

Tm-Stability' : ⊢ Δ ≡ⱼ Γ → Γ ⊢ a ∷ A
    → Δ ⊢ a ∷ A
Tm-Stability' = tmStability'
