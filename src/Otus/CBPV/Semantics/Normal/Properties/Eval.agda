{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Semantics.Normal.Properties.Eval where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped
open import Otus.CBPV.Semantics.Normal.Domain
open import Otus.CBPV.Semantics.Normal.Eval
open import Otus.CBPV.Semantics.Normal.Quote

open PropositionalEq
open Function
open Product

private
  variable
    Γ₁ Γ₂ : Context
    x y : ℕ
    γ₁ γ₂  : Substitution
    a₁ a₂ : Tm _
    t₁ t₂ u₁ u₂ v₁ v₂ : Dom _
    E₁ E₂ e₁ e₂ : Closure _
    p₁ p₂ : Arguments
    ρ₁ ρ₂ θ₁ θ₂ : Env

payload : ∀ {a b} → VRet a ≡ VRet b → a ≡ b
payload refl = refl

closure₁Inversion : ⟦ ⟨ a₁ ⟩ ρ₁ ⟧⇐ [ v₁ ]ₐ ⇝ v₂ → ⟦ a₁ ⟧ ρ₁ ++ v₁ ⇝ v₂
closure₁Inversion (EClosure₁ ⟦a⟧⇝v) = ⟦a⟧⇝v

envLenCong : ρ₁ ≡ ρ₂
    → ∥ ρ₁ ∥≡ x → ∥ ρ₂ ∥≡ y
    → x ≡ y
splitCong : t₁ ≡ t₂ → Split t₁ u₁ v₁ → Split t₂ u₂ v₂ → (u₁ ≡ u₂) × (v₁ ≡ v₂)
appCong : t₁ ≡ t₂ → u₁ ≡ u₂
    → App⟨ t₁ ∣ u₁ ⟩⇝ v₁ → App⟨ t₂ ∣ u₂ ⟩⇝ v₂
    → v₁ ≡ v₂
forceCong : t₁ ≡ t₂ → Forced t₁ v₁ → Forced t₂ v₂ → v₁ ≡ v₂
evalCtxCong : Γ₁ ≡ Γ₂
    → ↑ Γ₁ ⇝ ρ₁ → ↑ Γ₂ ⇝ ρ₂
    → ρ₁ ≡ ρ₂
evalSbCong : γ₁ ≡ γ₂ → ρ₁ ≡ ρ₂
    → ⟦ γ₁ ⟧ˢ ρ₁ ⇝ θ₁ → ⟦ γ₂ ⟧ˢ ρ₂ ⇝ θ₂
    → θ₁ ≡ θ₂
evalCong : a₁ ≡ a₂ → ρ₁ ≡ ρ₂
    → ⟦ a₁ ⟧ ρ₁ ⇝ t₁ → ⟦  a₂ ⟧ ρ₂ ⇝ t₂
    → t₁ ≡ t₂
evalClosureCong : e₁ ≡ e₂ → p₁ ≡ p₂
  → ⟦ e₁ ⟧⇐ p₁ ⇝ t₁ → ⟦ e₂ ⟧⇐ p₂ ⇝ t₂
  → t₁ ≡ t₂

-- envLenCong : ρ₁ ≡ ρ₂
--    → ∥ ρ₁ ∥≡ x → ∥ ρ₂ ∥≡ y
--    → x ≡ y
envLenCong refl p₁ p₂ with p₁ | p₂
... | ESEmpty | ESEmpty = refl
... | ESExt p₁' | ESExt p₂' = cong suc (envLenCong refl p₁' p₂')

splitCong refl ESingle ESingle = refl , refl
splitCong refl ESingleN ESingleN = refl , refl
splitCong refl EPair EPair = refl , refl
splitCong refl (EPairN l) (EPairN r) = refl , cong (↑ _ ∷_) (evalClosureCong refl refl l r)

-- appCong : t₁ ≡ t₂ → u₁ ≡ u₂
--     → App⟨ t₁ ∣ u₁ ⟩⇝ v₁ → App⟨ t₂ ∣ u₂ ⟩⇝ v₂
--     → v₁ ≡ v₂
appCong refl refl (EAppBeta p₁) (EAppBeta p₂) = evalClosureCong refl refl p₁ p₂
appCong refl refl (EAppN p₁) (EAppN p₂) =
  cong (λ x → ↑ NApp _ _ ∷ x) (evalClosureCong refl refl p₁ p₂)

forceCong refl EForce EForce = refl
forceCong refl EForceN EForceN = refl

-- evalCtxCong : Γ₁ ≡ Γ₂
--     → ↑ Γ₁ ⇝ ρ₁ → ↑ Γ₂ ⇝ ρ₂
--     → ρ₁ ≡ ρ₂
evalCtxCong refl ECEmpty ECEmpty = refl
evalCtxCong refl (ECExt ctx₁ ty₁ len₁) (ECExt ctx₂ ty₂ len₂) = let
    ρEq = evalCtxCong refl ctx₁ ctx₂
    nEq = envLenCong ρEq len₁ len₂
    TEq = evalCong refl ρEq ty₁ ty₂
  in cong₂ _++_ ρEq (cong₂ ↑_∷_ (cong NVar nEq) TEq)

-- evalSbCong : γ₁ ≡ γ₂ → ρ₁ ≡ ρ₂
--     → ⟦ γ₁ ⟧ˢ ρ₁ ⇝ θ₁ → ⟦ γ₂ ⟧ˢ ρ₂ ⇝ θ₂
--     → θ₁ ≡ θ₂
evalSbCong refl refl ESbId ESbId = refl
evalSbCong refl refl (ESbDropₛ p₁) (ESbDropₛ p₂) = ++≡-inv (evalSbCong refl refl p₁ p₂)
    where
      ++≡-inv : ∀ {θ₁ θ₂ : Env} {t₁ t₂ : Value} → θ₁ ++ t₁ ≡ θ₂ ++ t₂ → θ₁ ≡ θ₂
      ++≡-inv {_} {_} {_} {_} refl = refl
evalSbCong refl refl (ESbExt p₁ q₁) (ESbExt p₂ q₂) =
  cong₂ _++_ (evalSbCong refl refl p₁ p₂) (evalCong refl refl q₁ q₂)
evalSbCong refl refl (ESbComp p₁ q₁) (ESbComp p₂ q₂) =
  evalSbCong refl (evalSbCong refl refl p₁ p₂) q₁ q₂

-- evalCong : a₁ ≡ a₂ → ρ₁ ≡ ρ₂
--     → ⟦ a₁ ⟧ ρ₁ ⇝ t₁ → ⟦  a₂ ⟧ ρ₂ ⇝ t₂
--     → t₁ ≡ t₂
evalCong refl refl ETmVarᶻ ETmVarᶻ = refl
evalCong refl refl (ETmVarˢ p₁ u) (ETmVarˢ p₂ .u) = evalCong refl refl p₁ p₂
evalCong refl refl (ETmPi p₁ B) (ETmPi p₂ .B) =
  cong₂ VPi (evalCong refl refl p₁ p₂) refl
evalCong refl refl ETmLam ETmLam = refl
evalCong refl refl (ETmApp p₁ q₁ r₁) (ETmApp p₂ q₂ r₂) =
  appCong (evalCong refl refl p₁ p₂) (evalCong refl refl q₁ q₂) r₁ r₂
evalCong refl refl ETmSig₀ ETmSig₀ = refl
evalCong refl refl ETmTuple₀ ETmTuple₀ = refl
evalCong refl refl (ETmSig₁ l) (ETmSig₁ r) = cong VSig₁ (evalCong refl refl l r)
evalCong refl refl (ETmTuple₁ l) (ETmTuple₁ r) = cong VTuple₁ (evalCong refl refl l r)
evalCong refl refl (ETmSigma l _) (ETmSigma r _) = cong (λ T → VSigma T _) (evalCong refl refl l r)
evalCong refl refl (ETmPair a b) (ETmPair c d) = cong₂ VPair (evalCong refl refl a c) (evalCong refl refl b d)
evalCong refl refl (ETmFst p l) (ETmFst q r) = proj₁ (splitCong (evalCong refl refl p q) l r)
evalCong refl refl (ETmSnd p l) (ETmSnd q r) = proj₂ (splitCong (evalCong refl refl p q) l r)
evalCong refl refl (ETmU x) (ETmU y) = cong VU (evalCong refl refl x y)
evalCong refl refl (ETmThunk x) (ETmThunk y) = cong VThunk (evalCong refl refl x y)
evalCong refl refl (ETmForce a f) (ETmForce b g) = forceCong (evalCong refl refl a b) f g
evalCong refl refl (ETmFree x) (ETmFree y) = cong (VFree _) (evalCong refl refl x y)
evalCong refl refl (ETmRet x) (ETmRet y) = cong VRet (evalCong refl refl x y)
evalCong refl refl (ETmBindRet t k a) (ETmBindRet u l b) with evalCong refl refl t u
... | eq = appCong (evalCong refl refl k l) (payload eq) a b
evalCong refl refl (ETmBindRet t _ _) (ETmBindN u _ _ _) with () ← evalCong refl refl t u
evalCong refl refl (ETmBindN u _ _ _) (ETmBindRet t _ _) with () ← evalCong refl refl t u
evalCong refl refl (ETmBindN t A X k) (ETmBindN u B Y l) with evalCong refl refl t u
... | refl = let
    result = evalCong refl refl X Y
    arg = evalCong refl refl k l
    frame = cong₄ (NLet _) (evalCong refl refl A B) result refl arg
  in cong₂ ↑_∷_ frame result
evalCong refl refl (ETmSubst p₁ q₁) (ETmSubst p₂ q₂) =
  evalCong refl (evalSbCong refl refl p₁ p₂) q₁ q₂
evalCong refl refl ETmUniv ETmUniv = refl

-- evalClosureCong : e₁ ≡ e₂ → p₁ ≡ p₂
--   → ⟦ e₁ ⟧⇐ p₁ ⇝ t₁ → ⟦ e₂ ⟧⇐ p₂ ⇝ t₂
--   → t₁ ≡ t₂
evalClosureCong refl refl (EClosure₁ p₁) (EClosure₁ p₂) =
  evalCong refl refl p₁ p₂
appConv : v₁ ≡ v₂ → App⟨ t₁ ∣ u₁ ⟩⇝ v₁ → App⟨ t₁ ∣ u₁ ⟩⇝ v₂
appConv refl = id
