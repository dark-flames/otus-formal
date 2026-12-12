{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Untyped.Term where

open import Otus.Utils
open import Otus.Syntax.Untyped.Universe

open Nat

infixl 9 _◀_
infixl 8 _∘_
infixl 11 _∙_
infixl 10 _[_]ₑ

data Substitution : Set
data Term : Set

Type : Set
Type = Term

data Term where
    Var     : ℕ → Term
    Pi      : Type → Type → Term
    Lam     : Term → Term
    _∙_     : Term → Term → Term
    Id      : Type → Term → Term → Type
    Refl    : Term
    Nat     : Term
    Zero    : Term
    Succ    : Term → Term
    NatElim : Term → Term → Term → Term → Term
    Univ    : Universe → Type
    _[_]ₑ   : Term → Substitution → Term

data Substitution where
    drop : ℕ → Substitution
    _◀_  : Substitution → Term → Substitution
    _∘_  : Substitution → Substitution → Substitution

idₛ : Substitution
idₛ = drop 0

lift : Substitution → Substitution
lift γ = (γ ∘ drop 1) ◀ Var 0