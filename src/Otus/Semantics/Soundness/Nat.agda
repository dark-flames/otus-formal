{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Nat where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Syntax.Typed.Cumulativity
open import Otus.Semantics.Completeness.Relation.PER using (_~_∈_)
open import Otus.Semantics.Normal.Quote

open Product

private
  variable
    Γ : Context
    A a b c T : Term

readNatElimSound : Γ ⊢ NatElim A a b c ∷ T
  → Γ ⊢ NatElim A a b c ≡ⱼ readNatElim A a b c ∷ T
readNatElimSound {A = A} {a} {b} p with natElimView A a b
... | natRec = tmEqRefl p
... | natEta = let
    _ , _ , _ , Γ⊢c∷ℕ , steps = natElimTmInversion p
    sb = section (tyNat (tmWfCtx Γ⊢c∷ℕ)) Γ⊢c∷ℕ
    -- TmEqNatEta gives equality at Nat. The motive gives Nat [ idₛ ◀ c ]ₑ,
    -- and steps carries equality at that type to the assigned type T.
    eta = tmEqConv' (TmEqNatEta Γ⊢c∷ℕ) (tyEqNatSubst sb)
  in convert TmEqConv TmEqCum steps eta

open import Otus.Semantics.Normal
open import Otus.Semantics.Soundness.Weakening
open import Otus.Semantics.Completeness.Relation.Nat
open PropositionalEq

private
  variable
    Δ : Context
    n : ℕ
    v w : Value
    e : Neutral

-- A successor retains its computable predecessor for dependent elimination.
data NatReal (Γ : Context) (a : Term) : Value → Set where
  realZero : Γ ⊢ a ≡ⱼ Zero ∷ Nat → NatReal Γ a VZero
  realSucc : Γ ⊢ a ≡ⱼ Succ b ∷ Nat → NatReal Γ b v → NatReal Γ a (VSucc v)
  realNeutral : Γ ⊢ a ∷ Nat → NeutralAt Γ a Nat e → NatReal Γ a (↑ e ∷ VNat)

natTyped : NatReal Γ a v → Γ ⊢ a ∷ Nat
natTyped (realZero p) = proj₁ (tmEqWf p)
natTyped (realSucc p _) = proj₁ (tmEqWf p)
natTyped (realNeutral a _) = a

natRealEq : Γ ⊢ a ≡ⱼ b ∷ Nat → NatReal Γ b v → NatReal Γ a v
natRealEq eq (realZero p) = realZero (TmEqTrans eq p)
natRealEq eq (realSucc p pred) = realSucc (TmEqTrans eq p) pred
natRealEq eq (realNeutral b p) = realNeutral (proj₁ (tmEqWf eq))
  (neutralEq (TmEqSym eq) (tyEqRefl (tyNat (tmWfCtx b))) p)

natRealWk : NatReal Γ a v → Wk Δ n Γ → NatReal Δ (a [ drop n ]ₑ) v
natRealWk (realZero eq) r = let g = wkSub r
  in realZero (TmEqTrans (TmEqConv (tmEqSubst₁ eq g) (tyEqNatSubst g)) (TmEqZeroSubst g))
natRealWk (realSucc eq p) r = let g = wkSub r
  in realSucc (TmEqTrans (TmEqConv (tmEqSubst₁ eq g) (tyEqNatSubst g)) (TmEqSuccSubst (TmSucc (natTyped p)) g))
              (natRealWk p r)
natRealWk (realNeutral a p) r = let
    g = wkSub r
    t = TmSubst a g
  in realNeutral (TmTyConv t (tyEqNatSubst g)) (neutralEq (tmEqRefl t) (tyEqNatSubst g) (neutralWk a p r))

natRealRead : NatReal Γ a v → Σ[ b ∈ Term ] ⌈ ↓ v ∷ VNat ⌉ (ctxLength Γ) ≡ᵣ b × Γ ⊢ a ≡ⱼ b ∷ Nat
natRealRead (realZero Γ⊢a≡Z) = Zero , RbZero , Γ⊢a≡Z
natRealRead (realSucc Γ⊢a≡Sb real-b) with natRealRead real-b
...| c , ⌈v⌉≡c , Γ⊢b≡c = Succ c , RbSucc ⌈v⌉≡c , TmEqTrans Γ⊢a≡Sb (TmEqSucc Γ⊢b≡c)
natRealRead (realNeutral Γ⊢a∷Nat neutral) with neutral (wkId (tmWfCtx Γ⊢a∷Nat))
...| b , ⌈e⌉≡b , Γ⊢a[id]≡b = b , RbNNat ⌈e⌉≡b , readTmId Γ⊢a∷Nat Γ⊢a[id]≡b

natRealNormal : NatReal Γ a v → NormalAt Γ a Nat (↓ v ∷ VNat)
natRealNormal real-a wk with natRealRead (natRealWk real-a wk)
...| b , ⌈v⌉≡b , Δ⊢a[drop]≡b = b , ⌈v⌉≡b , tmEqConv' Δ⊢a[drop]≡b (tyEqNatSubst (wkSub wk))

natRealRespect : v ~ w ∈ ⟦Nat⟧ → NatReal Γ a v → NatReal Γ a w
natRealRespect PERZero (realZero eq) = realZero eq
natRealRespect (PERSuc p) (realSucc eq v) = realSucc eq (natRealRespect p v)
natRealRespect (PERNatRefl eq) (realNeutral a p) = realNeutral a λ {Δ} r → let
    b , l , q = p r
    b′ , l′ , h = eq (ctxLength Δ)
  in b , quoteNeConv (quoteNeCong refl refl l′ l) h , q
