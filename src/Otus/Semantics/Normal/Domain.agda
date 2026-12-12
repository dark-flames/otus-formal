{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Normal.Domain where

open import Otus.Utils
open import Otus.Syntax.Untyped

private
  variable
    n : ℕ

data Value : Set
data Neutral : Set
data Normal : Set
data Env : Set

VType : Set
VType = Value

infixl 9 ⟨_⟩_ ↑_∷_
infixl 8 ↓_∷_
infixl 7 _++_

data Closure : Set where
  ⟨_⟩_ : Term → Env → Closure

open Closure

data Arguments : Set where
  [_]ₐ : Value → Arguments
  [_,,_]ₐ : Value → Value → Arguments


-- data Value : Set
data Value where
  VPi  : Value → Closure → Value
  VLam : Closure → Value
  VSig₀ : VType
  VSig₁ : VType → VType
  VSigma : VType → Closure → VType
  VTuple₀ : Value
  VTuple₁ : Value → Value
  VPair : Value → Value → Value
  VId : VType → Value → Value → Value
  VRefl : Value
  VNat : Value
  VZero : Value
  VSucc : Value → Value
  VUniv : Universe → Value
  ↑_∷_ : Neutral → VType → Value
open Value

-- data Neutral : Set
data Neutral where
  NVar : ℕ → Neutral
  NFst : Neutral → Neutral
  NSnd : Neutral → Neutral
  NApp : Neutral → Normal → Neutral
  -- The path type determines the two fresh arguments of the motive.
  NJ : VType → Value → Normal → Neutral → Neutral
  NNatElim : Closure → Value → Closure → Neutral → Neutral

open Neutral

-- data Normal : Set
data Normal where
  -- Readback uses this type to η-expand a value at a Pi type.
  ↓_∷_ : Value → VType → Normal

open Normal

-- data Env : Set
data Env where
    [] : Env
    _++_ : Env → Value → Env

open Env