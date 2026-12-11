{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Nat where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Syntax.Typed.Cumulativity
open import Otus.Semantics.Normal.Quote

open Product

private
  variable
    Γ : Context
    A a b c T : Term

readNatElimSound : Γ ⊢ NatElim A a b c ∷ T
  → Γ ⊢ NatElim A a b c ≡ⱼ readNatElim A a b c ∷ T
readNatElimSound {A = A} {a} {b} p with natElimView A a b
... | natRec = tmEqRefl p
... | natEta = let
    _ , _ , _ , Γ⊢c∷ℕ , steps = natElimTmInversion p
    sb = section (tyNat (tmWfCtx Γ⊢c∷ℕ)) Γ⊢c∷ℕ
    eta = tmEqConv' (TmEqNatEta Γ⊢c∷ℕ) (tyEqNatSubst sb)
  in convert TmEqConv TmEqCum steps eta
