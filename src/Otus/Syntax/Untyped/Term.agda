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
    -- Right-nested telescopes have three shapes. The final field is
    -- separate so that it never stores an extra inhabitant of Sig₀.
    Sig₀    : Type
    Sig₁    : Type → Type
    Sigma   : Type → Type → Type
    Tuple₀  : Term
    Tuple₁  : Term → Term
    Pair    : Term → Term → Term
    Fst     : Term → Term
    Snd     : Term → Term
    Id      : Type → Term → Term → Type
    Refl    : Term
    -- The first three fields annotate the path consumed by J P d p.
    J       : Type → Term → Term → Term → Term → Term → Term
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

-- The second argument of the motive is a path from the fixed base a
-- to the new variable. Its universe need not be the carrier universe.
paths : Type → Term → Type
paths A a = Id (A [ drop 1 ]ₑ) (a [ drop 1 ]ₑ) (Var 0)

Motive : Type → Term → Universe → Type
Motive A a j = Pi A (Pi (paths A a) (Univ j))
