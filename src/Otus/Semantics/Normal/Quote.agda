{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Normal.Quote where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal.Domain
open import Otus.Semantics.Normal.Eval

open Optional using (just; nothing)

private
  variable
    π : Arrow _ _
    l : Universe
    x y j : ℕ
    ι : Stage
    s : Sort
    X : Comp
    k : Val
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
data ReadMotive : Object → Object → Object → ℕ → Obj → Set
-- data ⌈_⌉_≡ᵣ_ : ∀ {s} → Normal s → ℕ → Tm s → Set
data ⌈_⌉_≡ᵣ_ where
  RbLam : App⟨ t ∣ ↑ NVar x ∷ T ⟩⇝ u → ⟦ E ⟧⇐ [ ↑ NVar x ∷ T ]ₐ ⇝ W′ → ⌈ ↓ u ∷ W′ ⌉ 1 + x ≡ᵣ a
      → ⌈ ↓ t ∷ VPi π T E ⌉ x ≡ᵣ Lam π a
  RbTuple₀ : ⌈ ↓ VTuple₀ {ι} ∷ VSig₀ ⌉ x ≡ᵣ Tuple₀
  RbN₀ : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ ↓ (↑ n ∷ VSig₀) ∷ VSig₀ ⌉ x ≡ᵣ a
  RbTuple₁ : Split v t nothing → ⌈ ↓ t ∷ T ⌉ x ≡ᵣ a
      → ⌈ ↓ v ∷ VSig₁ T ⌉ x ≡ᵣ Tuple₁ a
  RbPair : Split v t (just u) → ⟦ E ⟧⇐ [ t ]ₐ ⇝ W′ → ⌈ ↓ t ∷ T ⌉ x ≡ᵣ a → ⌈ ↓ u ∷ W′ ⌉ x ≡ᵣ b
      → ⌈ ↓ v ∷ VSigma T E ⌉ x ≡ᵣ Pair a b
  RbRefl : ⌈ ↓ VRefl ∷ VId T t u ⌉ x ≡ᵣ Refl
  RbNId : ⌈ n ⌉ⁿ x ≡ᵣ a
      → ⌈ ↓ (↑ n ∷ V) ∷ VId T t u ⌉ x ≡ᵣ a
  RbZero : ⌈ ↓ VZero ∷ VNat ⌉ x ≡ᵣ Zero
  RbSucc : ⌈ ↓ t ∷ VNat ⌉ x ≡ᵣ a
      → ⌈ ↓ VSucc t ∷ VNat ⌉ x ≡ᵣ Succ a
  RbNNat : ⌈ n ⌉ⁿ x ≡ᵣ a
      → ⌈ ↓ (↑ n ∷ T) ∷ VNat ⌉ x ≡ᵣ a
  RbQuote : ⌈ ↓ v ∷ T ⌉ x ≡ᵣ a → ⌈ ↓ VQuote v ∷ VLift T ⌉ x ≡ᵣ Quote a
  RbNLift : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ ↓ (↑ n ∷ V) ∷ VLift T ⌉ x ≡ᵣ a
  RbThunk : Forced v t → ⌈ ↓ t ∷ T ⌉ x ≡ᵣ a
    → ⌈ ↓ v ∷ VU T ⌉ x ≡ᵣ Thunk a
  RbRet : ⌈ ↓ v ∷ T ⌉ x ≡ᵣ a → ⌈ ↓ VRet v ∷ VFree j T ⌉ x ≡ᵣ Ret j a
  RbNFree : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ ↓ (↑ n ∷ V) ∷ VFree j T ⌉ x ≡ᵣ a
  RbNe : ⌈ n ⌉ⁿ x ≡ᵣ a
      → ⌈ ↓ (↑ n ∷ T) ∷ (↑ m ∷ W′) ⌉ x ≡ᵣ a
  RbTy : ⌈ V ⌉ᵗʸ x ≡ᵣ A
      → ⌈ ↓ V ∷ VUniv l ⌉ x ≡ᵣ A

-- η-expand the motive at a fresh endpoint and a fresh path to it.
-- Only the resulting type is quoted, so its level is not part of NJ.
data ReadMotive where
  RbMotive : App⟨ v ∣ ↑ NVar x ∷ T ⟩⇝ w
    → App⟨ w ∣ ↑ NVar (1 + x) ∷ VId T t (↑ NVar x ∷ T) ⟩⇝ W′
    → ⌈ W′ ⌉ᵗʸ 2 + x ≡ᵣ B
    → ReadMotive T t v x (Lam object (Lam object B))

-- data ⌈_⌉ⁿ_≡ᵣ_ : ∀ {s} → Neutral s → ℕ → Tm s → Set
data ⌈_⌉ⁿ_≡ᵣ_ where
  -- The motive binds one fresh object. The step binds both the
  -- predecessor at level x and the hypothesis at level x + 1.
  RbNNatElim : ⟦ E ⟧⇐ [ ↑ NVar x ∷ VNat ]ₐ ⇝ W′ → ⌈ W′ ⌉ᵗʸ 1 + x ≡ᵣ A
      → ⟦ E ⟧⇐ [ VZero ]ₐ ⇝ V → ⌈ ↓ t ∷ V ⌉ x ≡ᵣ a
      → ⟦ E ⟧⇐ [ VSucc (↑ NVar x ∷ VNat) ]ₐ ⇝ W
      → ⟦ e ⟧⇐ [ ↑ NVar x ∷ VNat ,, ↑ NVar (1 + x) ∷ W′ ]ₐ ⇝ u
      → ⌈ ↓ u ∷ W ⌉ 2 + x ≡ᵣ b
      → ⌈ n ⌉ⁿ x ≡ᵣ c
      → ⌈ NNatElim E t e n ⌉ⁿ x ≡ᵣ NatElim A a b c
  -- Convert the variable’s level y to a de Bruijn index at depth x.
  RbNVar : ⌈ NVar {ι} y ⌉ⁿ x ≡ᵣ Var (x ∸ (1 + y))
  RbNFst : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ NFst n ⌉ⁿ x ≡ᵣ Fst a
  RbNSnd : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ NSnd n ⌉ⁿ x ≡ᵣ Snd a
  RbNJ : ∀ {P d} → ⌈ VId T t u ⌉ᵗʸ x ≡ᵣ Id A a b → ReadMotive T t v x P
      → ⌈ p ⌉ x ≡ᵣ d → ⌈ n ⌉ⁿ x ≡ᵣ c
      → ⌈ NJ (VId T t u) v p n ⌉ⁿ x ≡ᵣ J A a b P d c
  RbNSplice : ∀ {t} {h : SpliceHead t} → ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ ↓ t ∷ VFree 0 (VLift T) ⌉ x ≡ᵣ a
      → ⌈ NSplice T h ⌉ⁿ x ≡ᵣ Splice A a
  RbNForce : ⌈ n ⌉ⁿ x ≡ᵣ a → ⌈ NForce n ⌉ⁿ x ≡ᵣ Force a
  -- Reify the continuation at a fresh argument. Its result is a
  -- suspension, so readback at VU V also performs thunk η.
  RbNLet : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ V ⌉ᵗʸ x ≡ᵣ X → ⌈ n ⌉ⁿ x ≡ᵣ a →
    App⟨ w ∣ ↑ NVar x ∷ T ⟩⇝ v → ⌈ ↓ v ∷ VU V ⌉ suc x ≡ᵣ k
    → ⌈ NLet j T V n w ⌉ⁿ x ≡ᵣ Bind j A X a (Lam meta k)
  RbNApp : ⌈ n ⌉ⁿ x ≡ᵣ f → ⌈ p ⌉ x ≡ᵣ a
      → ⌈ NApp π n p ⌉ⁿ x ≡ᵣ f ∙[ π ] a

-- data ⌈_⌉ᵗʸ_≡ᵣ_ : ∀ {s} → Dom s → ℕ → Tm s → Set
data ⌈_⌉ᵗʸ_≡ᵣ_ where
  RbNTy : ⌈ n ⌉ⁿ x ≡ᵣ A
      → ⌈ ↑ n ∷ T ⌉ᵗʸ x ≡ᵣ A
  RbSig₀ : ⌈ VSig₀ {ι} ⌉ᵗʸ x ≡ᵣ Sig₀
  RbSig₁ : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ VSig₁ T ⌉ᵗʸ x ≡ᵣ Sig₁ A
  RbSigma : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⟦ E ⟧⇐ [ ↑ NVar x ∷ T ]ₐ ⇝ W′ → ⌈ W′ ⌉ᵗʸ 1 + x ≡ᵣ B
      → ⌈ VSigma T E ⌉ᵗʸ x ≡ᵣ Sigma A B
  RbPi : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⟦ E ⟧⇐ [ ↑ NVar x ∷ T ]ₐ ⇝ W′ → ⌈ W′ ⌉ᵗʸ 1 + x ≡ᵣ B
      → ⌈ VPi π T E ⌉ᵗʸ x ≡ᵣ Pi π A B
  -- For a function carrier, read back both endpoints in η-long form.
  RbId : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ ↓ t ∷ T ⌉ x ≡ᵣ a → ⌈ ↓ u ∷ T ⌉ x ≡ᵣ b
      → ⌈ VId T t u ⌉ᵗʸ x ≡ᵣ Id A a b
  RbLift : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ VLift T ⌉ᵗʸ x ≡ᵣ LiftT A
  RbNat : ⌈ VNat ⌉ᵗʸ x ≡ᵣ Nat
  RbU : ⌈ T ⌉ᵗʸ x ≡ᵣ X → ⌈ VU T ⌉ᵗʸ x ≡ᵣ U X
  RbFree : ⌈ T ⌉ᵗʸ x ≡ᵣ A → ⌈ VFree j T ⌉ᵗʸ x ≡ᵣ Free j A
  RbUniv : ⌈ VUniv {s} l ⌉ᵗʸ x ≡ᵣ Univ l
