{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Semantics.Normal.Eval where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped
open import Otus.CBPV.Semantics.Normal.Domain

private
  variable
    l : Universe
    x j : ℕ
    s : Pol
    X k : Comp
    Γ : Context
    γ δ : Substitution
    A B P p f a b c d : Tm _
    R T W′ V r t u v w : Dom _
    n m : Neutral _
    E e : Closure _
    ρ ρ₁ ρ₂ ρ₃ : Env

infix 6 ↑_⇝_ ⟦_⟧ˢ_⇝_ ⟦_⟧_⇝_ ⟦_⟧⇐_⇝_ App⟨_∣_⟩⇝_

data ∥_∥≡_ : Env → ℕ → Set
data ↑_⇝_ : Context → Env → Set
data  ⟦_⟧ˢ_⇝_ : Substitution → Env → Env → Set
data  ⟦_⟧_⇝_ : ∀ {s} → Tm s → Env → Dom s → Set
data  ⟦_⟧⇐_⇝_ : ∀ {s} → Closure s → Arguments → Dom s → Set

-- Eliminators
data Split : Value → Value → Value → Set
data App⟨_∣_⟩⇝_ : Computation → Value → Computation → Set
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
  ETmVarᶻ : ⟦ Var 0 ⟧ ρ ++ t ⇝ t
  ETmVarˢ : ⟦ Var x ⟧ ρ ⇝ t → (u : Value)
    → ⟦ Var (1 + x) ⟧ ρ ++ u ⇝ t
  ETmPi : ⟦ A ⟧ ρ ⇝ T → (B : Comp)
    → ⟦ Pi A B ⟧ ρ ⇝ VPi T (⟨ B ⟩ ρ)
  ETmLam : ⟦ Lam a ⟧ ρ ⇝ VLam (⟨ a ⟩ ρ)
  ETmApp : ⟦ f ⟧ ρ ⇝ t → ⟦ a ⟧ ρ ⇝ u → App⟨ t ∣ u ⟩⇝ v
    → ⟦ f ∙ a ⟧ ρ ⇝ v
  ETmSig₀ : ⟦ Sig₀ ⟧ ρ ⇝ VSig₀
  ETmTuple₀ : ⟦ Tuple₀ ⟧ ρ ⇝ VTuple₀
  ETmSig₁ : ⟦ A ⟧ ρ ⇝ T → ⟦ Sig₁ A ⟧ ρ ⇝ VSig₁ T
  ETmTuple₁ : ⟦ a ⟧ ρ ⇝ t → ⟦ Tuple₁ a ⟧ ρ ⇝ VTuple₁ t
  ETmSigma : ⟦ A ⟧ ρ ⇝ T → (B : Val) → ⟦ Sigma A B ⟧ ρ ⇝ VSigma T (⟨ B ⟩ ρ)
  ETmPair : ⟦ a ⟧ ρ ⇝ t → ⟦ b ⟧ ρ ⇝ u → ⟦ Pair a b ⟧ ρ ⇝ VPair t u
  ETmFst : ⟦ p ⟧ ρ ⇝ v → Split v t u → ⟦ Fst p ⟧ ρ ⇝ t
  ETmSnd : ⟦ p ⟧ ρ ⇝ v → Split v t u → ⟦ Snd p ⟧ ρ ⇝ u
  ETmU : ⟦ X ⟧ ρ ⇝ T → ⟦ U X ⟧ ρ ⇝ VU T
  ETmThunk : ⟦ a ⟧ ρ ⇝ t → ⟦ Thunk a ⟧ ρ ⇝ VThunk t
  ETmForce : ⟦ a ⟧ ρ ⇝ t → Forced t u → ⟦ Force a ⟧ ρ ⇝ u
  ETmFree : ⟦ A ⟧ ρ ⇝ T → ⟦ Free j A ⟧ ρ ⇝ VFree j T
  ETmRet : ⟦ a ⟧ ρ ⇝ t → ⟦ Ret j a ⟧ ρ ⇝ VRet t
  ETmBindRet : ⟦ a ⟧ ρ ⇝ VRet t → ⟦ k ⟧ ρ ⇝ w → App⟨ w ∣ t ⟩⇝ v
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
-- Both projections share a single split. At the last field even a
-- neutral scrutinee has the empty record as its suffix.
data Split where
  ESingle : Split (VTuple₁ t) t VTuple₀
  ESingleN : Split (↑ n ∷ VSig₁ T) (↑ NFst n ∷ T) VTuple₀
  EPair : Split (VPair t u) t u
  EPairN : ⟦ E ⟧⇐ [ ↑ NFst n ∷ T ]ₐ ⇝ W′
    → Split (↑ n ∷ VSigma T E) (↑ NFst n ∷ T) (↑ NSnd n ∷ W′)

-- data App⟨_∣_⟩⇝_ : Computation → Value → Computation → Set
data App⟨_∣_⟩⇝_ where
  EAppBeta : ⟦ e ⟧⇐ [ t ]ₐ ⇝ u
    → App⟨ VLam e ∣ t ⟩⇝ u
  EAppN : ⟦ E ⟧⇐ [ t ]ₐ ⇝ W′
    → App⟨ ↑ n ∷ VPi T E ∣ t ⟩⇝ ↑ NApp n (↓ t ∷ T) ∷ W′

data Forced where
  EForce : Forced (VThunk t) t
  EForceN : Forced (↑ n ∷ VU T) (↑ NForce n ∷ T)
