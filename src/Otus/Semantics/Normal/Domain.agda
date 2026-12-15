{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Normal.Domain where

open import Otus.Utils
open import Otus.Syntax.Untyped

data Dom : Sort → Set
data Neutral : Sort → Set
data Normal : Sort → Set
data Env : Set

Bound : Stage → Set
Bound ι = Dom (bindable ι)

Arg : ∀ {ι s} → Arrow ι s → Set
Arg {ι} _ = Bound ι

Res : ∀ {ι s} → Arrow ι s → Set
Res {s = s} _ = Dom s

Object Value Computation : Set
Object = Dom obj
Value = Dom val
Computation = Dom cmp

data SpliceHead : Computation → Set

infixl 9 ⟨_⟩_ ↑_∷_
infixl 8 ↓_∷_
infixl 7 _++_

data Closure (s : Sort) : Set where
  ⟨_⟩_ : Tm s → Env → Closure s

data Arguments : Set where
  [_]ₐ : ∀ {ι} → Bound ι → Arguments
  [_,,_]ₐ : Object → Object → Arguments

data Dom where
  VUniv : ∀ {s} → Universe → Dom s
  ↑_∷_ : ∀ {s} → Neutral s → Dom s → Dom s

  VSig₀ : ∀ {ι} → Bound ι
  VSig₁ : ∀ {ι} → Bound ι → Bound ι
  VSigma : ∀ {ι} → Bound ι → Closure (bindable ι) → Bound ι
  VTuple₀ : ∀ {ι} → Bound ι
  VTuple₁ : ∀ {ι} → Bound ι → Bound ι
  VPair : ∀ {ι} → Bound ι → Bound ι → Bound ι
  VU : Computation → Value
  VThunk : Computation → Value

  VId : Object → Object → Object → Object
  VRefl : Object
  VNat VZero : Object
  VSucc : Object → Object
  VLift VQuote : Object → Value

  VPi  : ∀ {ι s} → Arrow ι s → Bound ι → Closure s → Dom s
  VLam : ∀ {ι s} → Arrow ι s → Closure s → Dom s
  VFree : ℕ → Value → Computation
  VRet : Value → Computation

-- Object heads are variables or stuck splices. Meta values start at
-- variables, computations at force. Preserve the order of app and let
-- frames even when a let produces another function.
data Neutral where
  NVar : ∀ {ι} → ℕ → Neutral (bindable ι)
  NFst NSnd : ∀ {ι} → Neutral (bindable ι) → Neutral (bindable ι)
  NSplice : Object → ∀ {v} → SpliceHead v → Neutral obj
  NJ : Object → Object → Normal obj → Neutral obj → Neutral obj
  NNatElim : Closure obj → Object → Closure obj → Neutral obj → Neutral obj
  NForce : Neutral val → Neutral cmp
  NApp : ∀ {ι s} → Arrow ι s → Neutral s → Normal (bindable ι) → Neutral s
  NLet : ℕ → Value → Computation → Neutral cmp → Computation → Neutral cmp

-- These are the only two producers that can head a stuck splice.
-- The index recovers the original computation for typed readback.
data SpliceHead where
  ReturnedCode : (n : Neutral val) (V : Value) → SpliceHead (VRet (↑ n ∷ V))
  StuckComp : (n : Neutral cmp) (V : Computation) → SpliceHead (↑ n ∷ V)

data Normal where
  ↓_∷_ : ∀ {s} → Dom s → Dom s → Normal s

data Env where
  [] : Env
  _++_ : ∀ {ι} → Env → Bound ι → Env
