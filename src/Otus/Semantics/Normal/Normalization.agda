{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Normal.Normalization where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal.Domain
open import Otus.Semantics.Normal.Eval
open import Otus.Semantics.Normal.Quote
open import Otus.Semantics.Normal.Properties

open PropositionalEq

private
  variable
    Γ : Context
    A a b c : Term

-- The graph of type-directed normalization in the reflected context.
record Nbe (Γ : Context) (A a b : Term) : Set where
  constructor nbe
  field
    {ρ} : Env
    {T v} : Value
    {x} : ℕ
    reflectCtx : ↑ Γ ⇝ ρ
    depth : ∥ ρ ∥≡ x
    evalTy : ⟦ A ⟧ ρ ⇝ T
    evalTm : ⟦ a ⟧ ρ ⇝ v
    readback : ⌈ ↓ v ∷ T ⌉ x ≡ᵣ b

nbeDet : Nbe Γ A a b → Nbe Γ A a c → b ≡ c
nbeDet (nbe ctx₁ len₁ ty₁ tm₁ rb₁) (nbe ctx₂ len₂ ty₂ tm₂ rb₂) = let
    ρEq = evalCtxCong refl ctx₁ ctx₂
    vEq = evalCong refl ρEq tm₁ tm₂
    TEq = evalCong refl ρEq ty₁ ty₂
  in quoteCong (cong₂ ↓_∷_ vEq TEq) (envLenCong ρEq len₁ len₂) rb₁ rb₂

record NbeTy (Γ : Context) (A B : Type) : Set where
  constructor nbeTy
  field
    {ρ} : Env
    {T} : Value
    {x} : ℕ
    reflectCtx : ↑ Γ ⇝ ρ
    depth : ∥ ρ ∥≡ x
    evalTy : ⟦ A ⟧ ρ ⇝ T
    readback : ⌈ T ⌉ᵗʸ x ≡ᵣ B

nbeTyDet : NbeTy Γ A b → NbeTy Γ A c → b ≡ c
nbeTyDet (nbeTy l n a p) (nbeTy r m b q) = let env = evalCtxCong refl l r
  in quoteTyCong (evalCong refl env a b) (envLenCong env n m) p q
