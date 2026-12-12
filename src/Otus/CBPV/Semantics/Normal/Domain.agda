{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Semantics.Normal.Domain where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped

data Dom : Pol → Set
data Neutral : Pol → Set
data Normal : Pol → Set
data Env : Set

Value Computation : Set
Value = Dom val
Computation = Dom cmp

infixl 9 ⟨_⟩_ ↑_∷_
infixl 8 ↓_∷_
infixl 7 _++_

data Closure (s : Pol) : Set where
  ⟨_⟩_ : Tm s → Env → Closure s

data Arguments : Set where
  [_]ₐ : Value → Arguments

data Dom where
  VUniv : ∀ {s} → Universe → Dom s
  ↑_∷_ : ∀ {s} → Neutral s → Dom s → Dom s

  VSig₀ : Value
  VSig₁ : Value → Value
  VSigma : Value → Closure val → Value
  VTuple₀ : Value
  VTuple₁ : Value → Value
  VPair : Value → Value → Value
  VU : Computation → Value
  VThunk : Computation → Value

  VPi  : Value → Closure cmp → Computation
  VLam : Closure cmp → Computation
  VFree : ℕ → Value → Computation
  VRet : Value → Computation

-- Every neutral computation starts at a force. The two frames
-- are ordered, including when a let produces another function.
data Neutral where
  NVar : ℕ → Neutral val
  NFst NSnd : Neutral val → Neutral val
  NForce : Neutral val → Neutral cmp
  NApp : Neutral cmp → Normal val → Neutral cmp
  NLet : ℕ → Value → Computation → Neutral cmp → Computation → Neutral cmp

data Normal where
  ↓_∷_ : ∀ {s} → Dom s → Dom s → Normal s

data Env where
  [] : Env
  _++_ : Env → Value → Env
