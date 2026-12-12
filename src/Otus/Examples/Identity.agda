{-# OPTIONS --without-K --safe #-}
module Otus.Examples.Identity where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Semantics hiding (ctxExt)

open Product
open PropositionalEq using (_≡_)

-- The same function occurs once as a variable and once η-expanded.
-- The carrier determines how to read both endpoints.
module FunctionEndpoints where
  F = Pi Nat Nat
  Γ = ε ◁ F
  f = Var 0
  fη = Lam (Var 1 ∙ Var 0)
  expanded = Lam ((f [ drop 1 ]ₑ) ∙ Var 0)

  ⊢F : ε ⊢ F
  ⊢F = tyPi (tyNat CEmp) (tyNat (ctxExt (tyNat CEmp)))

  Γ⊢F : Γ ⊢ F ∈ᵤ univ₀
  Γ⊢F = TmPi (TmNat (ctxExt ⊢F)) (TmNat (ctxExt (tyNat (ctxExt ⊢F))))

  Γ⊢f : Γ ⊢ f ∷ F
  Γ⊢f = let
      g = display ⊢F
      step = tyEqPiSubst ⊢F g
      reduce = tyEqPi (tySubst (tyNat CEmp) g) (tyEqNatSubst g)
                       (tyEqNatSubst (liftSb g (tyNat CEmp)))
    in TmTyConv (TmVarᶻ ⊢F) (tyEqTrans step reduce)

  ⊢endpoints : Γ ⊢ Id F f expanded
  ⊢endpoints = tyRussel (TmId Γ⊢F Γ⊢f (proj₂ (tmEqWf (TmEqPiEta Γ⊢f))))

  endpoints⇓ : Γ ⊢ Id F f expanded ⇓ᵗʸ Id F fη fη
  endpoints⇓ = let
      runF = ETmPi ETmNat Nat
      ↑Γ = ECExt ECEmpty runF ESEmpty
      f∙x = EAppN (EClosure₁ ETmNat)
      app = ETmApp (ETmSubst (ESbDropₛ ESbId) ETmVarᶻ) ETmVarᶻ f∙x
      read = RbNNat (RbNApp RbNVar (RbNNat RbNVar))
      left = RbLam f∙x (EClosure₁ ETmNat) read
      right = RbLam (EAppBeta (EClosure₁ app)) (EClosure₁ ETmNat) read
    in nbeTy ↑Γ (ESExt ESEmpty) (ETmId (ETmPi ETmNat Nat) ETmVarᶻ ETmLam)
         (RbId (RbPi RbNat (EClosure₁ ETmNat) RbNat) left right)

  unique : proj₁ (normalizationTy ⊢endpoints) ≡ Id F fη fη
  unique = proj₂ (proj₂ (normalizationTy ⊢endpoints)) endpoints⇓

  reflAtη : Γ ⊢ Refl ∷ Id F f expanded
  reflAtη = TmTyConv (TmRefl Γ⊢f)
    (tyEqRussel (TmEqId (tmEqRefl Γ⊢F) (tmEqRefl Γ⊢f) (TmEqPiEta Γ⊢f)))
