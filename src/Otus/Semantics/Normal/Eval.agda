{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Normal.Eval where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal.Domain 

private
  variable
    l : Universe
    x : ℕ
    Γ : Context
    γ δ : Substitution
    A B P p f a b c d : Term
    R T U V r t u v w : Value
    n m : Neutral
    E e : Closure
    ρ ρ₁ ρ₂ ρ₃ : Env

infix 6 ↑_⇝_ ⟦_⟧ˢ_⇝_ ⟦_⟧_⇝_ ⟦_⟧⇐_⇝_ App⟨_∣_⟩⇝_ NatElim⟨_∣_∣_∣_⟩⇝_

data ∥_∥≡_ : Env → ℕ → Set
data ↑_⇝_ : Context → Env → Set
data  ⟦_⟧ˢ_⇝_ : Substitution → Env → Env → Set
data  ⟦_⟧_⇝_ : Term → Env → Value → Set
data  ⟦_⟧⇐_⇝_ : Closure → Arguments → Value → Set

---- eliminator
data Split : Value → Value → Value → Set
data App⟨_∣_⟩⇝_ : Value → Value → Value → Set
data NatElim⟨_∣_∣_∣_⟩⇝_ : Closure → Value → Closure → Value → Value → Set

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

-- data  ⟦_⟧_⇝_ : Term → Env → Value → Set
data  ⟦_⟧_⇝_ where
  ETmVarᶻ : ⟦ Var 0 ⟧ ρ ++ t ⇝ t
  ETmVarˢ : ⟦ Var x ⟧ ρ ⇝ t → (u : Value)
    → ⟦ Var (1 + x) ⟧ ρ ++ u ⇝ t
  ETmPi : ⟦ A ⟧ ρ ⇝ T → (B : Term)
    → ⟦ Pi A B ⟧ ρ ⇝ VPi T (⟨ B ⟩ ρ)
  ETmLam : ⟦ Lam a ⟧ ρ ⇝ VLam (⟨ a ⟩ ρ)
  ETmApp : ⟦ f ⟧ ρ ⇝ t → ⟦ a ⟧ ρ ⇝ u → App⟨ t ∣ u ⟩⇝ v
    → ⟦ f ∙ a ⟧ ρ ⇝ v
  ETmSig₀ : ⟦ Sig₀ ⟧ ρ ⇝ VSig₀
  ETmTuple₀ : ⟦ Tuple₀ ⟧ ρ ⇝ VTuple₀
  ETmSig₁ : ⟦ A ⟧ ρ ⇝ T → ⟦ Sig₁ A ⟧ ρ ⇝ VSig₁ T
  ETmTuple₁ : ⟦ a ⟧ ρ ⇝ t → ⟦ Tuple₁ a ⟧ ρ ⇝ VTuple₁ t
  ETmSigma : ⟦ A ⟧ ρ ⇝ T → (B : Term) → ⟦ Sigma A B ⟧ ρ ⇝ VSigma T (⟨ B ⟩ ρ)
  ETmPair : ⟦ a ⟧ ρ ⇝ t → ⟦ b ⟧ ρ ⇝ u → ⟦ Pair a b ⟧ ρ ⇝ VPair t u
  ETmFst : ⟦ p ⟧ ρ ⇝ v → Split v t u → ⟦ Fst p ⟧ ρ ⇝ t
  ETmSnd : ⟦ p ⟧ ρ ⇝ v → Split v t u → ⟦ Snd p ⟧ ρ ⇝ u
  ETmId : ⟦ A ⟧ ρ ⇝ T → ⟦ a ⟧ ρ ⇝ t → ⟦ b ⟧ ρ ⇝ u
    → ⟦ Id A a b ⟧ ρ ⇝ VId T t u
  ETmRefl : ⟦ Refl ⟧ ρ ⇝ VRefl
  ETmJRefl : ⟦ P ⟧ ρ ⇝ v → ⟦ d ⟧ ρ ⇝ w → ⟦ p ⟧ ρ ⇝ VRefl
    → ⟦ J A a b P d p ⟧ ρ ⇝ w
  -- Only a neutral path needs the annotations. Evaluate the motive at
  -- the base for readback of d and at the actual path for the result.
  ETmJN : ⟦ P ⟧ ρ ⇝ v → ⟦ d ⟧ ρ ⇝ w → ⟦ p ⟧ ρ ⇝ ↑ n ∷ U
    → ⟦ Id A a b ⟧ ρ ⇝ T
    → ⟦ P ∙ a ∙ Refl ⟧ ρ ⇝ V → ⟦ P ∙ b ∙ p ⟧ ρ ⇝ R
    → ⟦ J A a b P d p ⟧ ρ ⇝ ↑ NJ T v (↓ w ∷ V) n ∷ R
  ETmNat : ⟦ Nat ⟧ ρ ⇝ VNat
  ETmZero : ⟦ Zero ⟧ ρ ⇝ VZero
  ETmSucc : ⟦ a ⟧ ρ ⇝ t 
    → ⟦ Succ a ⟧ ρ ⇝ VSucc t
  ETmNatElim : ⟦ a ⟧ ρ ⇝ t → ⟦ c ⟧ ρ ⇝ u → NatElim⟨ ⟨ A ⟩ ρ ∣ t ∣ ⟨ b ⟩ ρ ∣ u ⟩⇝ v
    → ⟦ NatElim A a b c ⟧ ρ  ⇝ v 
  ETmSubst : ⟦ γ ⟧ˢ ρ₁ ⇝ ρ₂ → ⟦ a ⟧ ρ₂ ⇝ t
    → ⟦ a [ γ ]ₑ ⟧ ρ₁ ⇝ t
  ETmUniv : ⟦ Univ l ⟧ ρ ⇝ VUniv l

-- data  ⟦_⟧⇐_⇝_ : Closure → Arguments → Value → Set
data  ⟦_⟧⇐_⇝_ where
  EClosure₁ : ⟦ a ⟧ ρ ++ t ⇝ u
    → ⟦ ⟨ a ⟩ ρ ⟧⇐ [ t ]ₐ ⇝ u
  EClosure₂ : ⟦ a ⟧ ρ ++ t ++ u ⇝ v
    → ⟦ ⟨ a ⟩ ρ ⟧⇐  [ t ,, u ]ₐ ⇝ v

-- Both projections share a single split. At the last field even a
-- neutral scrutinee has the empty record as its suffix.
data Split where
  ESingle : Split (VTuple₁ t) t VTuple₀
  ESingleN : Split (↑ n ∷ VSig₁ T) (↑ NFst n ∷ T) VTuple₀
  EPair : Split (VPair t u) t u
  EPairN : ⟦ E ⟧⇐ [ ↑ NFst n ∷ T ]ₐ ⇝ U
    → Split (↑ n ∷ VSigma T E) (↑ NFst n ∷ T) (↑ NSnd n ∷ U)

-- data App⟨_∣_⟩⇝_ : Value → Value → Value → Set
data App⟨_∣_⟩⇝_ where
  EAppBeta : ⟦ e ⟧⇐ [ t ]ₐ ⇝ u
    → App⟨ VLam e ∣ t ⟩⇝ u
  EAppN : ⟦ E ⟧⇐ [ t ]ₐ ⇝ U
    → App⟨ ↑ n ∷ VPi T E ∣ t ⟩⇝ ↑ NApp n (↓ t ∷ T) ∷ U

-- data NatElim⟨_∣_∣_∣_⟩⇝_ : Closure → Value → Closure → Value → Value → Set
data NatElim⟨_∣_∣_∣_⟩⇝_ where
  ENatElimZero : NatElim⟨ E ∣ t ∣ e ∣ VZero ⟩⇝ t
  ENatElimSucc : NatElim⟨ E ∣ t ∣ e ∣ u ⟩⇝ v → ⟦ e ⟧⇐ [ u ,, v ]ₐ ⇝ w
    → NatElim⟨ E ∣ t ∣ e ∣ VSucc u ⟩⇝ w
  ENatElimN : ⟦ E ⟧⇐ [ ↑ n ∷ VNat ]ₐ ⇝ T
    → NatElim⟨ E ∣ t ∣ e ∣ ↑ n ∷ VNat ⟩⇝ ↑ NNatElim E t e n ∷ T
