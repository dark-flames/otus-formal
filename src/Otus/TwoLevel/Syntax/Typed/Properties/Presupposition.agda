{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Presupposition where

open import Otus.TwoLevel.Syntax.Untyped
open import Otus.Utils
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Fund
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Erase
import Otus.TwoLevel.Syntax.Typed.Presupposition.WfCtx as W
import Otus.TwoLevel.Syntax.Typed.Presupposition.Relation as R
import Otus.TwoLevel.Syntax.Typed.Presupposition.Utils.Univ as U

open PropositionalEq
open Product

private
  variable
    Γ Δ : Context
    γ γ₁ γ₂ : Substitution
    A B C : Tm _
    a b : Tm _
    u u₁ u₂ : Universe

tyWfCtx : Γ ⊢ A → ⊢ Γ
tyWfCtx p = ctxErase (W.tyWfCtx (tyFund p))

tmWfCtx : Γ ⊢ a ∷ A → ⊢ Γ
tmWfCtx p = ctxErase (W.tmWfCtx (tmFund p))

sbWfCtx : Γ ⊢ γ ⇒ Δ → ⊢ Γ
sbWfCtx p = ctxErase (W.sbWfCtx (sbFund p))

tyEqWfCtx : Γ ⊢ A ≡ⱼ B → ⊢ Γ
tyEqWfCtx p = ctxErase (W.tyEqWfCtx (tyEqFund p))

tmEqWfCtx : Γ ⊢ a ≡ⱼ b ∷ A → ⊢ Γ
tmEqWfCtx p = ctxErase (W.tmEqWfCtx (tmEqFund p))

sbEqWfCtx : Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → ⊢ Γ
sbEqWfCtx p = ctxErase (W.sbEqWfCtx (sbEqFund p))

ctxEqWf : ⊢ Γ ≡ⱼ Δ → ⊢ Γ × ⊢ Δ
ctxEqWf p = let wfΓ , wfΔ = W.ctxEqWf (ctxEqFund p) in ctxErase wfΓ , ctxErase wfΔ

tyUnivConv : Γ ⊢ A ∈ᵤ u₁ → u₁ ≡ u₂ → Γ ⊢ A ∈ᵤ u₂
tyUnivConv p q = tmErase (U.tyUnivConv (tmFund p) q)

tyUnivConv' : Γ ⊢ A ∈ᵤ u₁ → u₂ ≡ u₁ → Γ ⊢ A ∈ᵤ u₂
tyUnivConv' p q = tmErase (U.tyUnivConv' (tmFund p) q)

tyEqUnivConv : Γ ⊢ A ≡ⱼ B ∈ᵤ u₁ → u₁ ≡ u₂ → Γ ⊢ A ≡ⱼ B ∈ᵤ u₂
tyEqUnivConv p q = tmEqErase (U.tyEqUnivConv (tmEqFund p) q)

tyEqUnivConv' : Γ ⊢ A ≡ⱼ B ∈ᵤ u₁ → u₂ ≡ u₁ → Γ ⊢ A ≡ⱼ B ∈ᵤ u₂
tyEqUnivConv' p q = tmEqErase (U.tyEqUnivConv' (tmEqFund p) q)

liftTyUniv : ∀ {u} → (n : ℕ) → Γ ⊢ A ∈ᵤ u → Γ ⊢ A ∈ᵤ liftUniv n u
liftTyUniv n p = tmErase (U.liftTyUniv n (tmFund p))

liftTyEqUniv : ∀ {u} → (n : ℕ) → Γ ⊢ A ≡ⱼ B ∈ᵤ u → Γ ⊢ A ≡ⱼ B ∈ᵤ liftUniv n u
liftTyEqUniv n p = tmEqErase (U.liftTyEqUniv n (tmEqFund p))

liftTy : ∀ {u₁ u₂} → Γ ⊢ A ∈ᵤ u₁ → u₁ ⊆ u₂ → Γ ⊢ A ∈ᵤ u₂
liftTy p q = tmErase (U.liftTy (tmFund p) q)

liftTyEq : ∀ {u₁ u₂} → Γ ⊢ A ≡ⱼ B ∈ᵤ u₁ → u₁ ⊆ u₂ → Γ ⊢ A ≡ⱼ B ∈ᵤ u₂
liftTyEq p q = tmEqErase (U.liftTyEq (tmEqFund p) q)

tmEqRefl : Γ ⊢ a ∷ A → Γ ⊢ a ≡ⱼ a ∷ A
tmEqRefl p = tmEqErase (R.tmEqRefl (tmFund p))

tyEqRefl : Γ ⊢ A → Γ ⊢ A ≡ⱼ A
tyEqRefl p = tyEqErase (R.tyEqRefl (tyFund p))

sbEqRefl : Γ ⊢ γ ⇒ Δ → Γ ⊢ γ ≡ⱼ γ ⇒ Δ
sbEqRefl p = sbEqErase (R.sbEqRefl (sbFund p))

tyEqSym : Γ ⊢ A ≡ⱼ B → Γ ⊢ B ≡ⱼ A
tyEqSym p = tyEqErase (R.tyEqSym (tyEqFund p))

tyEqTrans : Γ ⊢ A ≡ⱼ B → Γ ⊢ B ≡ⱼ C
  → Γ ⊢ A ≡ⱼ C
tyEqTrans p q = tyEqErase (R.tyEqTrans (tyEqFund p) (tyEqFund q))

ctxEqExtRefl : ⊢ Γ ≡ⱼ Δ → Γ ⊢ A → Δ ⊢ A → ⊢ Γ ◁ A ≡ⱼ Δ ◁ A
ctxEqExtRefl p q r = ctxEqErase (R.ctxEqExtRefl (ctxEqFund p) (tyFund q) (tyFund r))
