{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Normal.Normalization where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal.Domain
open import Otus.TwoLevel.Semantics.Normal.Eval
open import Otus.TwoLevel.Semantics.Normal.Quote
open import Otus.TwoLevel.Semantics.Normal.Properties

open PropositionalEq

private
  variable
    Γ : Context
    A a b c : Tm _

-- The graph of type-directed normalization in the reflected context.
record Nbe {s : Sort} (Γ : Context) (A a b : Tm s) : Set where
  constructor nbe
  field
    {ρ} : Env
    {T v} : Dom s
    {x} : ℕ
    reflectCtx : ↑ Γ ⇝ ρ
    depth : ∥ ρ ∥≡ x
    evalTy : ⟦ A ⟧ ρ ⇝ T
    evalTm : ⟦ a ⟧ ρ ⇝ v
    readback : ⌈ ↓ v ∷ T ⌉ x ≡ᵣ b

infix 6 Nbe
syntax Nbe Γ A a b = Γ ⊢ a ∷ A ⇓ b

nbeDet : Γ ⊢ a ∷ A ⇓ b → Γ ⊢ a ∷ A ⇓ c → b ≡ c
nbeDet (nbe ↑Γ⇝ρ₁ ∥ρ₁∥≡x ⟦A⟧⇝T₁ ⟦a⟧⇝v₁ ⌈v₁⌉≡b)
       (nbe ↑Γ⇝ρ₂ ∥ρ₂∥≡y ⟦A⟧⇝T₂ ⟦a⟧⇝v₂ ⌈v₂⌉≡c) = let
    ρ₁≡ρ₂ = evalCtxCong refl ↑Γ⇝ρ₁ ↑Γ⇝ρ₂
    x≡y   = envLenCong ρ₁≡ρ₂ ∥ρ₁∥≡x ∥ρ₂∥≡y
    T₁≡T₂ = evalCong refl ρ₁≡ρ₂ ⟦A⟧⇝T₁ ⟦A⟧⇝T₂
    v₁≡v₂ = evalCong refl ρ₁≡ρ₂ ⟦a⟧⇝v₁ ⟦a⟧⇝v₂
  in quoteCong (cong₂ ↓_∷_ v₁≡v₂ T₁≡T₂) x≡y ⌈v₁⌉≡b ⌈v₂⌉≡c

record NbeTy {s : Sort} (Γ : Context) (A B : Tm s) : Set where
  constructor nbeTy
  field
    {ρ} : Env
    {T} : Dom s
    {x} : ℕ
    reflectCtx : ↑ Γ ⇝ ρ
    depth : ∥ ρ ∥≡ x
    evalTy : ⟦ A ⟧ ρ ⇝ T
    readback : ⌈ T ⌉ᵗʸ x ≡ᵣ B

infix 6 NbeTy
syntax NbeTy Γ A B = Γ ⊢ A ⇓ᵗʸ B

nbeTyDet : Γ ⊢ A ⇓ᵗʸ b → Γ ⊢ A ⇓ᵗʸ c → b ≡ c
nbeTyDet (nbeTy ↑Γ⇝ρ₁ ∥ρ₁∥≡x ⟦A⟧⇝T₁ ⌈T₁⌉≡b)
         (nbeTy ↑Γ⇝ρ₂ ∥ρ₂∥≡y ⟦A⟧⇝T₂ ⌈T₂⌉≡c) = let
    ρ₁≡ρ₂ = evalCtxCong refl ↑Γ⇝ρ₁ ↑Γ⇝ρ₂
    x≡y   = envLenCong ρ₁≡ρ₂ ∥ρ₁∥≡x ∥ρ₂∥≡y
    T₁≡T₂ = evalCong refl ρ₁≡ρ₂ ⟦A⟧⇝T₁ ⟦A⟧⇝T₂
  in quoteTyCong T₁≡T₂ x≡y ⌈T₁⌉≡b ⌈T₂⌉≡c
