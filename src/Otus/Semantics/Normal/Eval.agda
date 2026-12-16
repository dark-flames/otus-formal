{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Normal.Eval where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal.Domain

open Optional

private
  variable
    π : Arrow _ _
    l : Universe
    x j : ℕ
    ι : Stage
    s : Sort
    X : Comp
    k : Val
    Γ : Context
    γ δ : Substitution
    A B P p f a b c d : Tm _
    R T W′ V r t u v w : Dom _
    n m : Neutral _
    E e : Closure _
    ρ ρ₁ ρ₂ ρ₃ : Env

infix 6 ↑_⇝_ ⟦_⟧ˢ_⇝_ ⟦_⟧_⇝_ ⟦_⟧⇐_⇝_ App⟨_∣_⟩⇝_ NatElim⟨_∣_∣_∣_⟩⇝_

data ∥_∥≡_ : Env → ℕ → Set
data ↑_⇝_ : Context → Env → Set
data  ⟦_⟧ˢ_⇝_ : Substitution → Env → Env → Set
data  ⟦_⟧_⇝_ : ∀ {s} → Tm s → Env → Dom s → Set
data  ⟦_⟧⇐_⇝_ : ∀ {s} → Closure s → Arguments → Dom s → Set

-- Eliminators
data Split : ∀ {ι} → Bound ι → Bound ι → Maybe (Bound ι) → Set
data App⟨_∣_⟩⇝_ : ∀ {s ι} → Dom s → Bound ι → Dom s → Set
data NatElim⟨_∣_∣_∣_⟩⇝_ : Closure obj → Object → Closure obj → Object → Object → Set
data Spliced : Object → Computation → Object → Set
data Forced : Value → Computation → Set

-- data ∥_∥≡_ : Env → ℕ → Set
data ∥_∥≡_ where
  ESEmpty : ∥ [] ∥≡ 0
  ESExt : ∥ ρ ∥≡ x
    → ∥ ρ ++ u ∥≡ (1 + x)

-- data ↑_⇝_ : Context → Env → Set
data ↑_⇝_ where
  ECEmpty : ↑ ε ⇝ []
  -- The old environment has length x, so level x names the new variable.
  ECExt : ↑ Γ ⇝ ρ → ⟦ A ⟧ ρ ⇝ T → ∥ ρ ∥≡ x
    → ↑ Γ ◁ A ⇝ ρ ++ (↑ NVar x ∷ T)

-- data  ⟦_⟧ˢ_⇝_ : Substitution → Env → Env → Set
data  ⟦_⟧ˢ_⇝_  where
  ESbId : ⟦ idₛ ⟧ˢ ρ ⇝ ρ
  ESbDropₛ : ⟦ drop x ⟧ˢ ρ₁ ⇝ ρ₂ ++ u
    → ⟦ drop (1 + x) ⟧ˢ ρ₁ ⇝ ρ₂
  ESbExt : ⟦ γ ⟧ˢ ρ₁ ⇝ ρ₂ → ⟦ a ⟧ ρ₁ ⇝ u
    → ⟦ γ ◀ a ⟧ˢ ρ₁ ⇝ ρ₂ ++ u
  ESbComp : ⟦ γ ⟧ˢ ρ₁ ⇝ ρ₂ → ⟦ δ ⟧ˢ ρ₂ ⇝ ρ₃
    → ⟦ δ ∘ γ ⟧ˢ ρ₁ ⇝ ρ₃

-- data  ⟦_⟧_⇝_ : ∀ {s} → Tm s → Env → Dom s → Set
data  ⟦_⟧_⇝_ where
  ETmVarᶻ : ⟦ Var {ι} 0 ⟧ ρ ++ t ⇝ t
  ETmVarˢ : ⟦ Var x ⟧ ρ ⇝ t → (u : Bound ι)
    → ⟦ Var (1 + x) ⟧ ρ ++ u ⇝ t
  ETmPi : ⟦ A ⟧ ρ ⇝ T → (B : Dst π)
    → ⟦ Pi π A B ⟧ ρ ⇝ VPi π T (⟨ B ⟩ ρ)
  ETmLam : ⟦ Lam π a ⟧ ρ ⇝ VLam π (⟨ a ⟩ ρ)
  ETmApp : ⟦ f ⟧ ρ ⇝ t → ⟦ a ⟧ ρ ⇝ u → App⟨ t ∣ u ⟩⇝ v
    → ⟦ f ∙[ π ] a ⟧ ρ ⇝ v
  ETmSig₀ : ⟦ Sig₀ {ι} ⟧ ρ ⇝ VSig₀
  ETmTuple₀ : ⟦ Tuple₀ {ι} ⟧ ρ ⇝ VTuple₀
  ETmSig₁ : ⟦ A ⟧ ρ ⇝ T → ⟦ Sig₁ A ⟧ ρ ⇝ VSig₁ T
  ETmTuple₁ : ⟦ a ⟧ ρ ⇝ t → ⟦ Tuple₁ a ⟧ ρ ⇝ VTuple₁ t
  ETmSigma : ⟦ A ⟧ ρ ⇝ T → (B : Entry ι) → ⟦ Sigma A B ⟧ ρ ⇝ VSigma T (⟨ B ⟩ ρ)
  ETmPair : ⟦ a ⟧ ρ ⇝ t → ⟦ b ⟧ ρ ⇝ u → ⟦ Pair a b ⟧ ρ ⇝ VPair t u
  ETmFst : ∀ {rest} → ⟦ p ⟧ ρ ⇝ v → Split v t rest → ⟦ Fst p ⟧ ρ ⇝ t
  ETmSnd : ⟦ p ⟧ ρ ⇝ v → Split v t (just u) → ⟦ Snd p ⟧ ρ ⇝ u
  ETmId : ⟦ A ⟧ ρ ⇝ T → ⟦ a ⟧ ρ ⇝ t → ⟦ b ⟧ ρ ⇝ u
    → ⟦ Id A a b ⟧ ρ ⇝ VId T t u
  ETmRefl : ⟦ Refl ⟧ ρ ⇝ VRefl
  ETmJRefl : ⟦ P ⟧ ρ ⇝ v → ⟦ d ⟧ ρ ⇝ w → ⟦ p ⟧ ρ ⇝ VRefl
    → ⟦ J A a b P d p ⟧ ρ ⇝ w
  -- Only a neutral path needs the annotations. Evaluate the motive at
  -- the base for readback of d and at the actual path for the result.
  ETmJN : ⟦ P ⟧ ρ ⇝ v → ⟦ d ⟧ ρ ⇝ w → ⟦ p ⟧ ρ ⇝ ↑ n ∷ W′
    → ⟦ Id A a b ⟧ ρ ⇝ T
    → ⟦ P ∙[ object ] a ∙[ object ] Refl ⟧ ρ ⇝ V → ⟦ P ∙[ object ] b ∙[ object ] p ⟧ ρ ⇝ R
    → ⟦ J A a b P d p ⟧ ρ ⇝ ↑ NJ T v (↓ w ∷ V) n ∷ R
  ETmNat : ⟦ Nat ⟧ ρ ⇝ VNat
  ETmZero : ⟦ Zero ⟧ ρ ⇝ VZero
  ETmSucc : ⟦ a ⟧ ρ ⇝ t
    → ⟦ Succ a ⟧ ρ ⇝ VSucc t
  ETmNatElim : ⟦ a ⟧ ρ ⇝ t → ⟦ c ⟧ ρ ⇝ u → NatElim⟨ ⟨ A ⟩ ρ ∣ t ∣ ⟨ b ⟩ ρ ∣ u ⟩⇝ v
    → ⟦ NatElim A a b c ⟧ ρ ⇝ v
  ETmLift : ⟦ A ⟧ ρ ⇝ T → ⟦ LiftT A ⟧ ρ ⇝ VLift T
  ETmQuote : ⟦ a ⟧ ρ ⇝ t → ⟦ Quote a ⟧ ρ ⇝ VQuote t
  ETmSplice : ⟦ A ⟧ ρ ⇝ T → ⟦ a ⟧ ρ ⇝ t → Spliced T t u → ⟦ Splice A a ⟧ ρ ⇝ u
  ETmU : ⟦ X ⟧ ρ ⇝ T → ⟦ U X ⟧ ρ ⇝ VU T
  ETmThunk : ⟦ a ⟧ ρ ⇝ t → ⟦ Thunk a ⟧ ρ ⇝ VThunk t
  ETmForce : ⟦ a ⟧ ρ ⇝ t → Forced t u → ⟦ Force a ⟧ ρ ⇝ u
  ETmFree : ⟦ A ⟧ ρ ⇝ T → ⟦ Free j A ⟧ ρ ⇝ VFree j T
  ETmRet : ⟦ a ⟧ ρ ⇝ t → ⟦ Ret j a ⟧ ρ ⇝ VRet t
  ETmBindRet : ⟦ a ⟧ ρ ⇝ VRet t → ⟦ k ⟧ ρ ⇝ w → App⟨ w ∣ t ⟩⇝ u → Forced u v
    → ⟦ Bind j A X a k ⟧ ρ ⇝ v
  ETmBindN : ⟦ a ⟧ ρ ⇝ ↑ n ∷ W′ → ⟦ A ⟧ ρ ⇝ T → ⟦ X ⟧ ρ ⇝ R →
    ⟦ k ⟧ ρ ⇝ w
    → ⟦ Bind j A X a k ⟧ ρ ⇝ ↑ NLet j T R n w ∷ R
  ETmSubst : ⟦ γ ⟧ˢ ρ₁ ⇝ ρ₂ → ⟦ a ⟧ ρ₂ ⇝ t
    → ⟦ a [ γ ]ₑ ⟧ ρ₁ ⇝ t
  ETmUniv : ⟦ Univ {s} l ⟧ ρ ⇝ VUniv l

-- data  ⟦_⟧⇐_⇝_ : ∀ {s} → Closure s → Arguments → Dom s → Set
data  ⟦_⟧⇐_⇝_ where
  EClosure₁ : ⟦ a ⟧ ρ ++ t ⇝ u
    → ⟦ ⟨ a ⟩ ρ ⟧⇐ [ t ]ₐ ⇝ u
  EClosure₂ : ⟦ a ⟧ ρ ++ t ++ u ⇝ v
    → ⟦ ⟨ a ⟩ ρ ⟧⇐ [ t ,, u ]ₐ ⇝ v

-- A singleton has a first field but no second projection. This is
-- distinct from a binary pair whose second component is VTuple₀.
data Split where
  ESingle : Split (VTuple₁ t) t nothing
  ESingleN : Split (↑ n ∷ VSig₁ T) (↑ NFst n ∷ T) nothing
  EPair : Split (VPair t u) t (just u)
  EPairN : ⟦ E ⟧⇐ [ ↑ NFst n ∷ T ]ₐ ⇝ W′
    → Split (↑ n ∷ VSigma T E) (↑ NFst n ∷ T) (just (↑ NSnd n ∷ W′))

-- data App⟨_∣_⟩⇝_ : ∀ {s ι} → Dom s → Bound ι → Dom s → Set
data App⟨_∣_⟩⇝_ where
  EAppBeta : ∀ {t : Arg π} → ⟦ e ⟧⇐ [ t ]ₐ ⇝ u
    → App⟨ VLam π e ∣ t ⟩⇝ u
  EAppN : ⟦ E ⟧⇐ [ t ]ₐ ⇝ W′
    → App⟨ ↑ n ∷ VPi π T E ∣ t ⟩⇝ ↑ NApp π n (↓ t ∷ T) ∷ W′

data Forced where
  EForce : Forced (VThunk t) t
  EForceN : Forced (↑ n ∷ VU T) (↑ NForce n ∷ T)

data Spliced where
  ESplice : Spliced T (VRet (VQuote t)) t
  ESpliceRetN : Spliced T (VRet (↑ n ∷ V)) (↑ NSplice T (ReturnedCode n V) ∷ T)
  ESpliceN : Spliced T (↑ n ∷ V) (↑ NSplice T (StuckComp n V) ∷ T)

data NatElim⟨_∣_∣_∣_⟩⇝_ where
  ENatElimZero : NatElim⟨ E ∣ t ∣ e ∣ VZero ⟩⇝ t
  ENatElimSucc : NatElim⟨ E ∣ t ∣ e ∣ u ⟩⇝ v → ⟦ e ⟧⇐ [ u ,, v ]ₐ ⇝ w
    → NatElim⟨ E ∣ t ∣ e ∣ VSucc u ⟩⇝ w
  ENatElimN : ⟦ E ⟧⇐ [ ↑ n ∷ VNat ]ₐ ⇝ T
    → NatElim⟨ E ∣ t ∣ e ∣ ↑ n ∷ VNat ⟩⇝ ↑ NNatElim E t e n ∷ T
