{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Reason.Type where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties

open Product

private
  variable
    π : Arrow _ _
    s : Sort
    l : Universe
    Γ Δ Ξ : Context
    γ γ₁ γ₂ δ : Substitution
    A B C D : Tm _

-- Type Judgement

Ty-Pi : Γ ◁ A ⊢ B → Γ ⊢ Pi π A B
Ty-Pi Γ◁A⊢B = let
    _ , Γ⊢A = ctxExtInversion (tyWfCtx Γ◁A⊢B)
  in tyPi Γ⊢A Γ◁A⊢B

Ty-Univ : ⊢ Γ → Γ ⊢ Univ {s} l
Ty-Univ = tyUniv

Ty-Subst : Δ ⊢ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ (A [ γ ]ₑ)
Ty-Subst = tySubst

Ty-Russel : Γ ⊢ A ∷ Univ l
    → Γ ⊢ A
Ty-Russel = tyRussel

-- Definitional Type Equality

TyEq-Pi : Γ ⊢ A ≡ⱼ B → Γ ◁ A ⊢ C ≡ⱼ D
    → Γ ⊢ Pi π A C ≡ⱼ Pi π B D
TyEq-Pi Γ⊢A≡B Γ◁A⊢C≡D = let
    Γ⊢A , _ = tyEqWf Γ⊢A≡B
  in tyEqPi Γ⊢A Γ⊢A≡B Γ◁A⊢C≡D

TyEq-Subst : Δ ⊢ A ≡ⱼ B → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
        → Γ ⊢ A [ γ₁ ]ₑ ≡ⱼ B [ γ₂ ]ₑ
TyEq-Subst eq sbEq = tyEqSubst eq (proj₁ (sbEqWf sbEq)) sbEq

TyEq-Russel : Γ ⊢ A ≡ⱼ B ∷ Univ l
    → Γ ⊢ A ≡ⱼ B
TyEq-Russel = tyEqRussel

TyEq-PiSubst : Δ ⊢ Pi π A B → Γ ⊢ γ ⇒ Δ
        → Γ ⊢ Pi π A B [ γ ]ₑ ≡ⱼ Pi π ( A [ γ ]ₑ ) ( B [ liftAt A γ ]ₑ)
TyEq-PiSubst = tyEqPiSubst

TyEq-USubst : Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Univ {s} l [ γ ]ₑ ≡ⱼ Univ l
TyEq-USubst = tyEqUSubst

TyEq-SubstSubst : Ξ ⊢ A → Δ ⊢ δ ⇒ Ξ → Γ ⊢ γ ⇒ Δ
    → Γ ⊢  A [ δ ]ₑ [ γ ]ₑ ≡ⱼ A [ δ ∘ γ ]ₑ
TyEq-SubstSubst = tyEqSubstSubst

TyEq-SubstId : Γ ⊢ A
    → Γ ⊢ A [ idₛ ]ₑ ≡ⱼ A
TyEq-SubstId = tyEqSubstId
