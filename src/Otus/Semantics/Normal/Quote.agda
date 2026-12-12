{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Normal.Quote where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal.Domain
open import Otus.Semantics.Normal.Eval

private
  variable
    l : Universe
    x y : ℕ
    Γ : Context
    γ δ : Substitution
    A B f a b c : Term
    T U V W t u v w : Value
    n m : Neutral
    p : Normal
    E e : Closure
    ρ ρ₁ ρ₂ ρ₃ : Env

infix 6 ⌈_⌉_≡ᵣ_ ⌈_⌉ⁿ_≡ᵣ_ ⌈_⌉ᵗʸ_≡ᵣ_

data ⌈_⌉_≡ᵣ_ : Normal → ℕ → Term → Set
data ⌈_⌉ⁿ_≡ᵣ_ : Neutral → ℕ → Term → Set
data ⌈_⌉ᵗʸ_≡ᵣ_ : VType → ℕ → Term → Set
data ReadMotive : VType → Value → Value → ℕ → Term → Set


-- data ⌈_⌉_≡ᵣ_ : Normal → ℕ → Term → Set
data ⌈_⌉_≡ᵣ_ where
  RbLam : App⟨ t ∣ ↑ NVar x ∷ T ⟩⇝ u → ⟦ E ⟧⇐ [ ↑ NVar x ∷ T ]ₐ ⇝ U → ⌈ ↓ u ∷ U ⌉ 1 + x ≡ᵣ a
      → ⌈ ↓ t ∷ VPi T E ⌉ x ≡ᵣ Lam a
  RbTuple₀ : ⌈ ↓ VTuple₀ ∷ VSig₀ ⌉ x ≡ᵣ Tuple₀
  RbN₀ : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ ↓ (↑ n ∷ V) ∷ VSig₀ ⌉ x ≡ᵣ a
  RbTuple₁ : Split v t VTuple₀ → ⌈ ↓ t ∷ T ⌉ x ≡ᵣ a
      → ⌈ ↓ v ∷ VSig₁ T ⌉ x ≡ᵣ Tuple₁ a
  RbPair : Split v t u → ⟦ E ⟧⇐ [ t ]ₐ ⇝ U → ⌈ ↓ t ∷ T ⌉ x ≡ᵣ a → ⌈ ↓ u ∷ U ⌉ x ≡ᵣ b
      → ⌈ ↓ v ∷ VSigma T E ⌉ x ≡ᵣ Pair a b
  RbRefl : ⌈ ↓ VRefl ∷ VId T t u ⌉ x ≡ᵣ Refl
  RbNId : ⌈ n ⌉ⁿ x ≡ᵣ a
      → ⌈ ↓ (↑ n ∷ V) ∷ VId T t u ⌉ x ≡ᵣ a
  RbZero : ⌈ ↓ VZero ∷ VNat ⌉ x ≡ᵣ Zero
  RbSucc : ⌈ ↓ t ∷ VNat ⌉ x ≡ᵣ a
      → ⌈ ↓ VSucc t ∷ VNat ⌉ x ≡ᵣ Succ a
  RbNNat : ⌈ n ⌉ⁿ x ≡ᵣ a
      → ⌈ ↓ (↑ n ∷ T) ∷ VNat ⌉ x ≡ᵣ a
  RbNe : ⌈ n ⌉ⁿ x ≡ᵣ a
      → ⌈ ↓ (↑ n ∷ T) ∷ (↑ m ∷ U) ⌉ x ≡ᵣ a
  RbTy : ⌈ V ⌉ᵗʸ x ≡ᵣ A
      → ⌈ ↓ V ∷ VUniv l ⌉ x ≡ᵣ A


-- η-expand the motive at a fresh endpoint and a fresh path to it.
-- Only the resulting type is quoted, so its level is not part of NJ.
data ReadMotive where
  RbMotive : App⟨ v ∣ ↑ NVar x ∷ T ⟩⇝ w
    → App⟨ w ∣ ↑ NVar (1 + x) ∷ VId T t (↑ NVar x ∷ T) ⟩⇝ U
    → ⌈ U ⌉ᵗʸ 2 + x ≡ᵣ B
    → ReadMotive T t v x (Lam (Lam B))

-- data ⌈_⌉ⁿ_≡ᵣ_ : Neutral → ℕ → Term → Set
data ⌈_⌉ⁿ_≡ᵣ_ where
  -- Convert the variable’s level y to a de Bruijn index at depth x.
  RbNVar : ⌈ NVar y ⌉ⁿ x ≡ᵣ Var (x ∸ (1 + y))
  RbNFst : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ NFst n ⌉ⁿ x ≡ᵣ Fst a
  RbNSnd : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ NSnd n ⌉ⁿ x ≡ᵣ Snd a
  RbNApp : ⌈ n ⌉ⁿ x ≡ᵣ f → ⌈ p ⌉ x ≡ᵣ a
      → ⌈ NApp n p  ⌉ⁿ x ≡ᵣ f ∙ a
  RbNJ : ∀ {P d} → ⌈ VId T t u ⌉ᵗʸ x ≡ᵣ Id A a b → ReadMotive T t v x P
      → ⌈ p ⌉ x ≡ᵣ d → ⌈ n ⌉ⁿ x ≡ᵣ c
      → ⌈ NJ (VId T t u) v p n ⌉ⁿ x ≡ᵣ J A a b P d c
  -- A neutral scrutinee keeps the eliminator. Read the motive under
  -- one binder and the step under two.
  RbNNatElim : ⟦ E ⟧⇐ [ ↑ NVar x ∷ VNat ]ₐ ⇝ U → ⌈ U ⌉ᵗʸ 1 + x ≡ᵣ A
      → ⟦ E ⟧⇐ [ VZero ]ₐ ⇝ V → ⌈ ↓ t ∷ V ⌉ x ≡ᵣ a
      → ⟦ E ⟧⇐ [ VSucc (↑ NVar x ∷ VNat) ]ₐ ⇝ W
      → ⟦ e ⟧⇐ [ ↑ NVar x ∷ VNat ,, ↑ NVar (1 + x) ∷ U ]ₐ ⇝ u
      → ⌈ ↓ u ∷ W ⌉ 2 + x ≡ᵣ b
      → ⌈ n ⌉ⁿ x ≡ᵣ c
      → ⌈ NNatElim E t e n ⌉ⁿ x ≡ᵣ NatElim A a b c


-- data ⌈_⌉ᵗʸ_≡ᵣ_ : VType → ℕ → Term → Set
data ⌈_⌉ᵗʸ_≡ᵣ_ where
  RbNTy : ⌈ n ⌉ⁿ x ≡ᵣ A
      → ⌈ ↑ n ∷ T ⌉ᵗʸ x ≡ᵣ A
  RbSig₀ : ⌈ VSig₀ ⌉ᵗʸ x ≡ᵣ Sig₀
  RbSig₁ : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ VSig₁ T ⌉ᵗʸ x ≡ᵣ Sig₁ A
  RbSigma : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⟦ E ⟧⇐ [ ↑ NVar x ∷ T ]ₐ ⇝ U → ⌈ U ⌉ᵗʸ 1 + x ≡ᵣ B
      → ⌈ VSigma T E ⌉ᵗʸ x ≡ᵣ Sigma A B
  RbPi : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⟦ E ⟧⇐ [ ↑ NVar x ∷ T ]ₐ ⇝ U → ⌈ U ⌉ᵗʸ 1 + x ≡ᵣ B
      → ⌈ VPi T E ⌉ᵗʸ x ≡ᵣ Pi A B
  -- At a function carrier the endpoints are both read back η-long.
  RbId : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ ↓ t ∷ T ⌉ x ≡ᵣ a → ⌈ ↓ u ∷ T ⌉ x ≡ᵣ b
      → ⌈ VId T t u ⌉ᵗʸ x ≡ᵣ Id A a b
  RbNat : ⌈ VNat ⌉ᵗʸ x ≡ᵣ Nat
  RbUniv : ⌈ VUniv l ⌉ᵗʸ x ≡ᵣ Univ l
