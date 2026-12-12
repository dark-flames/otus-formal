{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Syntax.Untyped.Term where

open import Otus.Utils
open import Otus.Syntax.Untyped.Universe

open Nat

infixl 9 _◀_
infixl 8 _∘_
infixl 11 _∙_
infixl 10 _[_]ₑ

-- Both universes are Russell-style. Only the value polarity has
-- variables, and every binder and every substitution binds values.
data Pol : Set where
  val cmp : Pol

data Substitution : Set
data Tm : Pol → Set

Val Comp : Set
Val = Tm val
Comp = Tm cmp

data Tm where
  Var   : ℕ → Val
  Univ  : ∀ {s} → Universe → Tm s
  _[_]ₑ : ∀ {s} → Tm s → Substitution → Tm s

  Sig₀   : Val
  Sig₁   : Val → Val
  Sigma  : Val → Val → Val
  Tuple₀ : Val
  Tuple₁ : Val → Val
  Pair   : Val → Val → Val
  Fst Snd : Val → Val

  U     : Comp → Val
  Thunk : Comp → Val
  Force : Val → Comp
  Pi    : Val → Comp → Comp
  Lam   : Comp → Comp
  _∙_   : Comp → Val → Comp

  -- The tag counts fields after the first. Bind carries X and
  -- a continuation, so that its type survives an outer application.
  Free : ℕ → Val → Comp
  Ret  : ℕ → Val → Comp
  Bind : ℕ → Val → Comp → Comp → Comp → Comp

data Substitution where
    drop : ℕ → Substitution
    _◀_  : Substitution → Val → Substitution
    _∘_  : Substitution → Substitution → Substitution

idₛ : Substitution
idₛ = drop 0

lift : Substitution → Substitution
lift γ = (γ ∘ drop 1) ◀ Var 0

Uv : Universe → Val
Uv = Univ

Uc : Universe → Comp
Uc = Univ

Cont : Val → Comp → Comp
Cont A X = Pi A (X [ drop 1 ]ₑ)
