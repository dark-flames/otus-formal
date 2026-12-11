{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Weakening where

open import Otus.Utils
open import Otus.Syntax
import Otus.Syntax.Typed.Properties.Reason as Reason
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
wkTyComp {A = A} {n = n} {Ξ = Ξ} {k = k} Δ⊢A Γ≥Δ Ξ≥Γ = let
    open Reason.TyEqReason
    Γ⊢dropN⇒Δ = wkSub Γ≥Δ
    Ξ⊢dropK⇒Γ = wkSub Ξ≥Γ
    Ξ⊢drops⇒Δ = SbComp Γ⊢dropN⇒Δ Ξ⊢dropK⇒Γ
    _ , Ξ⊢drops≡dropK+N = dropCompEq Γ⊢dropN⇒Δ Ξ⊢dropK⇒Γ
  in Ξ ⊢begin-ty
       A [ drop n ]ₑ [ drop k ]ₑ
     ty-≡⟨ tyEqSubstSubst Δ⊢A Γ⊢dropN⇒Δ Ξ⊢dropK⇒Γ ⟩
       A [ drop n ∘ drop k ]ₑ
     ty-≡⟨ tyEqSubst₂ Δ⊢A Ξ⊢drops⇒Δ Ξ⊢drops≡dropK+N ⟩∣
       A [ drop (k + n) ]ₑ ∎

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

-- Readback in the identity environment produces an equality at A [ idₛ ]ₑ.
readTmId : Γ ⊢ a ∷ A → Γ ⊢ a [ idₛ ]ₑ ≡ⱼ b ∷ A [ idₛ ]ₑ → Γ ⊢ a ≡ⱼ b ∷ A
readTmId {Γ} {a} {A} {b} Γ⊢a∷A Γ⊢a[id]≡b = let
    open Reason.TmEqReason
    Γ⊢A[id]≡A = tyEqSubstId (tmWfTy Γ⊢a∷A)
  in Γ ⊢begin-tm
       a
     tm-≡⟨ TmEqSubstId Γ⊢a∷A ⟨
       a [ idₛ ]ₑ
     tm-≡⟨ TmEqConv Γ⊢a[id]≡b Γ⊢A[id]≡A ⟩∣
       b ∎∷ A

readTyId : Γ ⊢ A → Γ ⊢ A [ idₛ ]ₑ ≡ⱼ B → Γ ⊢ A ≡ⱼ B
readTyId {Γ} {A} {B} Γ⊢A Γ⊢A[id]≡B = let open Reason.TyEqReason
  in Γ ⊢begin-ty
       A
     ty-≡⟨ tyEqSubstId Γ⊢A ⟨
       A [ idₛ ]ₑ
     ty-≡⟨ Γ⊢A[id]≡B ⟩∣
       B ∎

readAt : Γ ⊢ a ∷ A → NormalAt Γ a A (↓ v ∷ T) → ⌈ ↓ v ∷ T ⌉ (ctxLength Γ) ≡ᵣ b → Γ ⊢ a ≡ⱼ b ∷ A
readAt Γ⊢a∷A normal ⌈v⌉≡b with normal (wkId (tmWfCtx Γ⊢a∷A))
...| c , ⌈v⌉≡c , Γ⊢a[id]≡c with quoteCong refl refl ⌈v⌉≡c ⌈v⌉≡b
...  | refl = readTmId Γ⊢a∷A Γ⊢a[id]≡c

readTyAt : Γ ⊢ A → TypeAt Γ A T → ⌈ T ⌉ᵗʸ (ctxLength Γ) ≡ᵣ B → Γ ⊢ A ≡ⱼ B
readTyAt Γ⊢A normal ⌈T⌉≡B with normal (wkId (tyWfCtx Γ⊢A))
...| C , ⌈T⌉≡C , Γ⊢A[id]≡C with quoteTyCong refl refl ⌈T⌉≡C ⌈T⌉≡B
...  | refl = readTyId Γ⊢A Γ⊢A[id]≡C

-- Two types glued to the same semantic type are judgmentally equal.
sameType : Γ ⊢ A → Γ ⊢ B → TypeAt Γ A T → TypeAt Γ B T → Γ ⊢ A ≡ⱼ B
sameType {Γ} {A} {B} Γ⊢A Γ⊢B normalA normalB = let
    open Reason.TyEqReason
    C , ⌈T⌉≡C , _ = normalA (wkId (tyWfCtx Γ⊢A))
  in Γ ⊢begin-ty
       A
     ty-≡⟨ readTyAt Γ⊢A normalA ⌈T⌉≡C ⟩
       C
     ty-≡⟨ readTyAt Γ⊢B normalB ⌈T⌉≡C ⟨∣
       B ∎
