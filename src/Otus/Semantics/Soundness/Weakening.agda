{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Weakening where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Semantics.Normal
open import Data.Nat.Properties using (m+n∸n≡m; +-identityʳ)
open import Relation.Binary.PropositionalEquality using (subst)

open Product
open PropositionalEq

private
  variable
    Γ Δ Ξ : Context
    A B a b c : Term
    n k : ℕ
    e : Neutral
    v T : Value
    u : Universe

ctxLength : Context → ℕ
ctxLength ε = 0
ctxLength (Γ ◁ A) = suc (ctxLength Γ)

reflectedLength : ∀ {Γ ρ n} → ↑ Γ ⇝ ρ → ∥ ρ ∥≡ n → n ≡ ctxLength Γ
reflectedLength ECEmpty ESEmpty = refl
reflectedLength (ECExt ctx _ _) (ESExt len) = cong suc (reflectedLength ctx len)

-- A world extension adds a telescope of well-formed binders.
data Wk : Context → ℕ → Context → Set where
  wkId : ⊢ Γ → Wk Γ 0 Γ
  wkExt : Wk Δ n Γ → Δ ⊢ A → Wk (Δ ◁ A) (suc n) Γ

wkSub : Wk Δ n Γ → Δ ⊢ drop n ⇒ Γ
wkSub (wkId ctx) = SbId ctx
wkSub (wkExt r A) = SbDropˢ (wkSub r) A

wkComp : Wk Δ n Γ → Wk Ξ k Δ → Wk Ξ (k + n) Γ
wkComp r (wkId _) = r
wkComp r (wkExt s A) = wkExt (wkComp r s) A

wkLength : Wk Δ n Γ → ctxLength Δ ≡ n + ctxLength Γ
wkLength (wkId _) = refl
wkLength (wkExt r _) = cong suc (wkLength r)

wkTmComp : Δ ⊢ a ∷ A → Wk Γ n Δ → Wk Ξ k Γ →
  Ξ ⊢ a [ drop n ]ₑ [ drop k ]ₑ ≡ⱼ a [ drop (k + n) ]ₑ ∷ A [ drop n ]ₑ [ drop k ]ₑ
wkTmComp a r s = let
    d = wkSub r
    g = wkSub s
    eq = proj₂ (dropCompEq d g)
    assoc = TmEqSubstSubst a d g
  in tmEqConv' (TmEqTrans assoc (tmEqSubst₂ a eq)) (tyEqSubstSubst (tmWfTy a) d g)

wkTyComp : Δ ⊢ A → Wk Γ n Δ → Wk Ξ k Γ →
  Ξ ⊢ A [ drop n ]ₑ [ drop k ]ₑ ≡ⱼ A [ drop (k + n) ]ₑ
wkTyComp A r s = let d = wkSub r
                     g = wkSub s
  in tyEqTrans (tyEqSubstSubst A d g) (tyEqSubst₂ A (SbComp d g) (proj₂ (dropCompEq d g)))

-- The syntax and semantics of a neutral agree after every weakening.
NeutralAt : Context → Term → Type → Neutral → Set
NeutralAt Γ a A e = ∀ {Δ k} → Wk Δ k Γ →
  Σ[ b ∈ Term ] ⌈ e ⌉ⁿ (ctxLength Δ) ≡ᵣ b × Δ ⊢ a [ drop k ]ₑ ≡ⱼ b ∷ A [ drop k ]ₑ

neutralWk : Γ ⊢ a ∷ A → NeutralAt Γ a A e → (r : Wk Δ n Γ) →
  NeutralAt Δ (a [ drop n ]ₑ) (A [ drop n ]ₑ) e
neutralWk a h r s = let b , rb , eq = h (wkComp r s)
  in b , rb , TmEqTrans (wkTmComp a r s) (tmEqConv' eq (wkTyComp (tmWfTy a) r s))

neutralEq : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ A ≡ⱼ B → NeutralAt Γ a A e → NeutralAt Γ b B e
neutralEq eq conv h r = let c , rb , q = h r
  in c , rb , TmEqConv (TmEqTrans (TmEqSym (tmEqSubst₁ eq (wkSub r))) q) (tyEqSubst₁ conv (wkSub r))

freshNeutral : Γ ⊢ A → NeutralAt (Γ ◁ A) (Var 0) (A [ drop 1 ]ₑ) (NVar (ctxLength Γ))
freshNeutral {Γ} {A = T} A {Δ} {k} r = let
    level = ≡-trans (cong (_∸ suc (ctxLength Γ)) (wkLength r)) (m+n∸n≡m k (suc (ctxLength Γ)))
  in Var k , quoteNeConv (cong Var level) RbNVar ,
     subst (λ n → Δ ⊢ Var 0 [ drop k ]ₑ ≡ⱼ Var n ∷ T [ drop 1 ]ₑ [ drop k ]ₑ)
           (+-identityʳ k) (TmEqSubstVarDrop (TmVarᶻ A) (wkSub r))

-- Naturals, functions and universe elements share the same syntax-facing readback.
NormalAt : Context → Term → Type → Normal → Set
NormalAt Γ a A t = ∀ {Δ k} → Wk Δ k Γ →
  Σ[ b ∈ Term ] ⌈ t ⌉ (ctxLength Δ) ≡ᵣ b × Δ ⊢ a [ drop k ]ₑ ≡ⱼ b ∷ A [ drop k ]ₑ

TypeAt : Context → Type → Value → Set
TypeAt Γ A T = ∀ {Δ k} → Wk Δ k Γ →
  Σ[ B ∈ Type ] ⌈ T ⌉ᵗʸ (ctxLength Δ) ≡ᵣ B × Δ ⊢ A [ drop k ]ₑ ≡ⱼ B

normalWk : Γ ⊢ a ∷ A → NormalAt Γ a A (↓ v ∷ T) → (r : Wk Δ n Γ) →
  NormalAt Δ (a [ drop n ]ₑ) (A [ drop n ]ₑ) (↓ v ∷ T)
normalWk a h r s = let b , rb , eq = h (wkComp r s)
  in b , rb , TmEqTrans (wkTmComp a r s) (tmEqConv' eq (wkTyComp (tmWfTy a) r s))

typeWk : Γ ⊢ A → TypeAt Γ A T → (r : Wk Δ n Γ) → TypeAt Δ (A [ drop n ]ₑ) T
typeWk A p r s = let B , rb , eq = p (wkComp r s)
  in B , rb , tyEqTrans (wkTyComp A r s) eq

normalEq : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ A ≡ⱼ B → NormalAt Γ a A (↓ v ∷ T) → NormalAt Γ b B (↓ v ∷ T)
normalEq eq conv h r = let c , rb , q = h r
  in c , rb , TmEqConv (TmEqTrans (TmEqSym (tmEqSubst₁ eq (wkSub r))) q) (tyEqSubst₁ conv (wkSub r))

typeEqAt : Γ ⊢ A ≡ⱼ B → TypeAt Γ A T → TypeAt Γ B T
typeEqAt eq h r = let C , rb , q = h r in C , rb , tyEqTrans (tyEqSym (tyEqSubst₁ eq (wkSub r))) q

readAt : Γ ⊢ a ∷ A → NormalAt Γ a A (↓ v ∷ T) → ⌈ ↓ v ∷ T ⌉ (ctxLength Γ) ≡ᵣ b → Γ ⊢ a ≡ⱼ b ∷ A
readAt a h rb with h (wkId (tmWfCtx a))
... | _ , rb′ , eq with quoteCong refl refl rb′ rb
... | refl = TmEqTrans (TmEqSym (TmEqSubstId a)) (TmEqConv eq (tyEqSubstId (tmWfTy a)))

readTyAt : Γ ⊢ A → TypeAt Γ A T → ⌈ T ⌉ᵗʸ (ctxLength Γ) ≡ᵣ B → Γ ⊢ A ≡ⱼ B
readTyAt A h rb with h (wkId (tyWfCtx A))
... | _ , rb′ , eq with quoteTyCong refl refl rb′ rb
... | refl = tyEqTrans (tyEqSym (tyEqSubstId A)) eq

-- Two types glued to the same semantic type are judgmentally equal.
sameType : Γ ⊢ A → Γ ⊢ B → TypeAt Γ A T → TypeAt Γ B T → Γ ⊢ A ≡ⱼ B
sameType A B p q = let _ , rb , _ = p (wkId (tyWfCtx A))
  in tyEqTrans (readTyAt A p rb) (tyEqSym (readTyAt B q rb))
