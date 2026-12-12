{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Semantics.Normal.Quote where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped
open import Otus.CBPV.Semantics.Normal.Domain
open import Otus.CBPV.Semantics.Normal.Eval

private
  variable
    l : Universe
    x y j : ℕ
    s : Pol
    X k : Comp
    Γ : Context
    γ δ : Substitution
    A B f a b c : Tm _
    T W′ V W t u v w : Dom _
    n m : Neutral _
    p : Normal _
    E e : Closure _
    ρ ρ₁ ρ₂ ρ₃ : Env

infix 6 ⌈_⌉_≡ᵣ_ ⌈_⌉ⁿ_≡ᵣ_ ⌈_⌉ᵗʸ_≡ᵣ_

data ⌈_⌉_≡ᵣ_ : ∀ {s} → Normal s → ℕ → Tm s → Set
data ⌈_⌉ⁿ_≡ᵣ_ : ∀ {s} → Neutral s → ℕ → Tm s → Set
data ⌈_⌉ᵗʸ_≡ᵣ_ : ∀ {s} → Dom s → ℕ → Tm s → Set
-- data ⌈_⌉_≡ᵣ_ : ∀ {s} → Normal s → ℕ → Tm s → Set
data ⌈_⌉_≡ᵣ_ where
  RbLam : App⟨ t ∣ ↑ NVar x ∷ T ⟩⇝ u → ⟦ E ⟧⇐ [ ↑ NVar x ∷ T ]ₐ ⇝ W′ → ⌈ ↓ u ∷ W′ ⌉ 1 + x ≡ᵣ a
      → ⌈ ↓ t ∷ VPi T E ⌉ x ≡ᵣ Lam a
  RbTuple₀ : ⌈ ↓ VTuple₀ ∷ VSig₀ ⌉ x ≡ᵣ Tuple₀
  RbN₀ : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ ↓ (↑ n ∷ V) ∷ VSig₀ ⌉ x ≡ᵣ a
  RbTuple₁ : Split v t VTuple₀ → ⌈ ↓ t ∷ T ⌉ x ≡ᵣ a
      → ⌈ ↓ v ∷ VSig₁ T ⌉ x ≡ᵣ Tuple₁ a
  RbPair : Split v t u → ⟦ E ⟧⇐ [ t ]ₐ ⇝ W′ → ⌈ ↓ t ∷ T ⌉ x ≡ᵣ a → ⌈ ↓ u ∷ W′ ⌉ x ≡ᵣ b
      → ⌈ ↓ v ∷ VSigma T E ⌉ x ≡ᵣ Pair a b
  RbThunk : Forced v t → ⌈ ↓ t ∷ T ⌉ x ≡ᵣ a
    → ⌈ ↓ v ∷ VU T ⌉ x ≡ᵣ Thunk a
  RbRet : ⌈ ↓ v ∷ T ⌉ x ≡ᵣ a → ⌈ ↓ VRet v ∷ VFree j T ⌉ x ≡ᵣ Ret j a
  RbNFree : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ ↓ (↑ n ∷ V) ∷ VFree j T ⌉ x ≡ᵣ a
  RbNe : ⌈ n ⌉ⁿ x ≡ᵣ a
      → ⌈ ↓ (↑ n ∷ T) ∷ (↑ m ∷ W′) ⌉ x ≡ᵣ a
  RbTy : ⌈ V ⌉ᵗʸ x ≡ᵣ A
      → ⌈ ↓ V ∷ VUniv l ⌉ x ≡ᵣ A

-- data ⌈_⌉ⁿ_≡ᵣ_ : ∀ {s} → Neutral s → ℕ → Tm s → Set
data ⌈_⌉ⁿ_≡ᵣ_ where
  -- Convert the variable’s level y to a de Bruijn index at depth x.
  RbNVar : ⌈ NVar y ⌉ⁿ x ≡ᵣ Var (x ∸ (1 + y))
  RbNFst : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ NFst n ⌉ⁿ x ≡ᵣ Fst a
  RbNSnd : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ NSnd n ⌉ⁿ x ≡ᵣ Snd a
  RbNForce : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ NForce n ⌉ⁿ x ≡ᵣ Force a
  -- X is stored on this frame. The final type of the whole spine
  -- can be unrelated to the result type of the continuation.
  RbNLet : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ V ⌉ᵗʸ x ≡ᵣ X → ⌈ n ⌉ⁿ x ≡ᵣ a →
    App⟨ w ∣ ↑ NVar x ∷ T ⟩⇝ v → ⌈ ↓ v ∷ V ⌉ suc x ≡ᵣ k
    → ⌈ NLet j T V n w ⌉ⁿ x ≡ᵣ Bind j A X a (Lam k)
  RbNApp : ⌈ n ⌉ⁿ x ≡ᵣ f → ⌈ p ⌉ x ≡ᵣ a
      → ⌈ NApp n p ⌉ⁿ x ≡ᵣ f ∙ a

-- data ⌈_⌉ᵗʸ_≡ᵣ_ : ∀ {s} → Dom s → ℕ → Tm s → Set
data ⌈_⌉ᵗʸ_≡ᵣ_ where
  RbNTy : ⌈ n ⌉ⁿ x ≡ᵣ A
      → ⌈ ↑ n ∷ T ⌉ᵗʸ x ≡ᵣ A
  RbSig₀ : ⌈ VSig₀ ⌉ᵗʸ x ≡ᵣ Sig₀
  RbSig₁ : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ VSig₁ T ⌉ᵗʸ x ≡ᵣ Sig₁ A
  RbSigma : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⟦ E ⟧⇐ [ ↑ NVar x ∷ T ]ₐ ⇝ W′ → ⌈ W′ ⌉ᵗʸ 1 + x ≡ᵣ B
      → ⌈ VSigma T E ⌉ᵗʸ x ≡ᵣ Sigma A B
  RbPi : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⟦ E ⟧⇐ [ ↑ NVar x ∷ T ]ₐ ⇝ W′ → ⌈ W′ ⌉ᵗʸ 1 + x ≡ᵣ B
      → ⌈ VPi T E ⌉ᵗʸ x ≡ᵣ Pi A B
  RbU : ⌈ T ⌉ᵗʸ x ≡ᵣ X → ⌈ VU T ⌉ᵗʸ x ≡ᵣ U X
  RbFree : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ VFree j T ⌉ᵗʸ x ≡ᵣ Free j A
  RbUniv : ⌈ VUniv {s} l ⌉ᵗʸ x ≡ᵣ Univ l
