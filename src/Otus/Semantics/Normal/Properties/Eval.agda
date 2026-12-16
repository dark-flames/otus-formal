{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Normal.Properties.Eval where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal.Domain
open import Otus.Semantics.Normal.Eval
open import Otus.Semantics.Normal.Quote

open Optional using (just; just-injective)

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
splitCong : ∀ {r₁ r₂} → t₁ ≡ t₂ → Split t₁ u₁ r₁ → Split t₂ u₂ r₂ → (u₁ ≡ u₂) × (r₁ ≡ r₂)
appCong : t₁ ≡ t₂ → u₁ ≡ u₂
    → App⟨ t₁ ∣ u₁ ⟩⇝ v₁ → App⟨ t₂ ∣ u₂ ⟩⇝ v₂
    → v₁ ≡ v₂
natElimCong : E₁ ≡ E₂ → t₁ ≡ t₂ → e₁ ≡ e₂ → u₁ ≡ u₂
    → NatElim⟨ E₁ ∣ t₁ ∣ e₁ ∣ u₁ ⟩⇝ v₁ → NatElim⟨ E₂ ∣ t₂ ∣ e₂ ∣ u₂ ⟩⇝ v₂
    → v₁ ≡ v₂
spliceCong : t₁ ≡ t₂ → u₁ ≡ u₂ → Spliced t₁ u₁ v₁ → Spliced t₂ u₂ v₂ → v₁ ≡ v₂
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
splitCong refl (EPairN l) (EPairN r) = refl , cong (λ T → just (↑ _ ∷ T)) (evalClosureCong refl refl l r)

-- appCong : t₁ ≡ t₂ → u₁ ≡ u₂
--     → App⟨ t₁ ∣ u₁ ⟩⇝ v₁ → App⟨ t₂ ∣ u₂ ⟩⇝ v₂
--     → v₁ ≡ v₂
appCong refl refl (EAppBeta {π = object} p₁) (EAppBeta p₂) = evalClosureCong refl refl p₁ p₂
appCong refl refl (EAppBeta {π = meta} p₁) (EAppBeta p₂) = evalClosureCong refl refl p₁ p₂
appCong refl refl (EAppN {π = object} p₁) (EAppN p₂) =
  cong (λ x → ↑ NApp _ _ _ ∷ x) (evalClosureCong refl refl p₁ p₂)
appCong refl refl (EAppN {π = meta} p₁) (EAppN p₂) =
  cong (λ x → ↑ NApp _ _ _ ∷ x) (evalClosureCong refl refl p₁ p₂)

spliceCong refl refl ESplice ESplice = refl
spliceCong refl refl ESpliceRetN ESpliceRetN = refl
spliceCong refl refl ESpliceN ESpliceN = refl
forceCong refl EForce EForce = refl
forceCong refl EForceN EForceN = refl

-- natElimCong : E₁ ≡ E₂ → t₁ ≡ t₂ → e₁ ≡ e₂ → u₁ ≡ u₂
--     → NatElim⟨ E₁ ∣ t₁ ∣ e₁ ∣ u₁ ⟩⇝ v₁ → NatElim⟨ E₂ ∣ t₂ ∣ e₂ ∣ u₂ ⟩⇝ v₂
--     → v₁ ≡ v₂
natElimCong refl refl refl refl ENatElimZero ENatElimZero = refl
natElimCong refl refl refl refl (ENatElimSucc p₁ q₁) (ENatElimSucc p₂ q₂) =
  evalClosureCong refl (cong₂ [_,,_]ₐ refl (natElimCong refl refl refl refl p₁ p₂)) q₁ q₂
natElimCong refl refl refl refl (ENatElimN p₁) (ENatElimN p₂) =
  cong (λ x → ↑ NNatElim _ _ _ _ ∷ x) (evalClosureCong refl refl p₁ p₂)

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
      ++≡-inv : ∀ {θ₁ θ₂ : Env} {ι κ} {t₁ : Bound ι} {t₂ : Bound κ} → θ₁ ++ t₁ ≡ θ₂ ++ t₂ → θ₁ ≡ θ₂
      ++≡-inv refl = refl
evalSbCong refl refl (ESbExt p₁ q₁) (ESbExt p₂ q₂) =
  cong₂ _++_ (evalSbCong refl refl p₁ p₂) (evalCong refl refl q₁ q₂)
evalSbCong refl refl (ESbComp p₁ q₁) (ESbComp p₂ q₂) =
  evalSbCong refl (evalSbCong refl refl p₁ p₂) q₁ q₂

-- evalCong : a₁ ≡ a₂ → ρ₁ ≡ ρ₂
--     → ⟦ a₁ ⟧ ρ₁ ⇝ t₁ → ⟦  a₂ ⟧ ρ₂ ⇝ t₂
--     → t₁ ≡ t₂
evalCong refl refl (ETmVarᶻ {ι = 𝕠}) ETmVarᶻ = refl
evalCong refl refl (ETmVarᶻ {ι = 𝕞}) ETmVarᶻ = refl
evalCong refl refl (ETmVarˢ p₁ u) (ETmVarˢ p₂ .u) = evalCong refl refl p₁ p₂
evalCong refl refl (ETmPi p₁ B) (ETmPi p₂ .B) =
  cong₂ (VPi _) (evalCong refl refl p₁ p₂) refl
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
evalCong refl refl (ETmSnd p l) (ETmSnd q r) = just-injective (proj₂ (splitCong (evalCong refl refl p q) l r))
evalCong refl refl (ETmId A a b) (ETmId A′ a′ b′) =
  cong₃ VId (evalCong refl refl A A′) (evalCong refl refl a a′) (evalCong refl refl b b′)
evalCong refl refl ETmRefl ETmRefl = refl
evalCong refl refl (ETmJRefl _ d _) (ETmJRefl _ d′ _) = evalCong refl refl d d′
evalCong refl refl (ETmJRefl _ _ p) (ETmJN _ _ q _ _ _) with () ← evalCong refl refl p q
evalCong refl refl (ETmJN _ _ p _ _ _) (ETmJRefl _ _ q) with () ← evalCong refl refl p q
evalCong refl refl (ETmJN P d p I D R) (ETmJN P′ d′ q I′ D′ R′) = let
    head : ∀ {n m T W′} → (↑ n ∷ T) ≡ (↑ m ∷ W′) → n ≡ m
    head = λ { refl → refl }
    base = cong₂ ↓_∷_ (evalCong refl refl d d′) (evalCong refl refl D D′)
    frame = cong₄ NJ (evalCong refl refl I I′) (evalCong refl refl P P′)
                     base (head (evalCong refl refl p q))
  in cong₂ ↑_∷_ frame (evalCong refl refl R R′)
evalCong refl refl ETmNat ETmNat = refl
evalCong refl refl ETmZero ETmZero = refl
evalCong refl refl (ETmSucc p₁) (ETmSucc p₂) =
  cong VSucc (evalCong refl refl p₁ p₂)
evalCong refl refl (ETmNatElim p₁ q₁ r₁) (ETmNatElim p₂ q₂ r₂) =
  natElimCong refl (evalCong refl refl p₁ p₂) refl (evalCong refl refl q₁ q₂) r₁ r₂
evalCong refl refl (ETmLift p) (ETmLift q) = cong VLift (evalCong refl refl p q)
evalCong refl refl (ETmQuote p) (ETmQuote q) = cong VQuote (evalCong refl refl p q)
evalCong refl refl (ETmSplice A p f) (ETmSplice B q g) =
  spliceCong (evalCong refl refl A B) (evalCong refl refl p q) f g
evalCong refl refl (ETmU x) (ETmU y) = cong VU (evalCong refl refl x y)
evalCong refl refl (ETmThunk x) (ETmThunk y) = cong VThunk (evalCong refl refl x y)
evalCong refl refl (ETmForce a f) (ETmForce b g) = forceCong (evalCong refl refl a b) f g
evalCong refl refl (ETmFree x) (ETmFree y) = cong (VFree _) (evalCong refl refl x y)
evalCong refl refl (ETmRet x) (ETmRet y) = cong VRet (evalCong refl refl x y)
evalCong refl refl (ETmBindRet t k a f) (ETmBindRet u l b g) with evalCong refl refl t u
... | eq = forceCong (appCong (evalCong refl refl k l) (payload eq) a b) f g
evalCong refl refl (ETmBindRet t _ _ _) (ETmBindN u _ _ _) with () ← evalCong refl refl t u
evalCong refl refl (ETmBindN u _ _ _) (ETmBindRet t _ _ _) with () ← evalCong refl refl t u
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
evalClosureCong refl refl (EClosure₂ p₁) (EClosure₂ p₂) =
  evalCong refl refl p₁ p₂

appConv : v₁ ≡ v₂ → App⟨ t₁ ∣ u₁ ⟩⇝ v₁ → App⟨ t₁ ∣ u₁ ⟩⇝ v₂
appConv refl = id

pairSplitCong : t₁ ≡ t₂ → Split t₁ u₁ (just v₁) → Split t₂ u₂ (just v₂) → (u₁ ≡ u₂) × (v₁ ≡ v₂)
pairSplitCong eq l r = let a , b = splitCong eq l r in a , just-injective b
