{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Typed.Presupposition.Erase where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Syntax.Typed.Base

import Otus.Syntax.Typed.Presupposition.Base as P

open Product

private
  variable
    Γ Δ : Context
    A B : Type
    a b : Term
    γ γ₁ γ₂  : Substitution


ctxErase : P.⊢ Γ → ⊢ Γ 
tyErase  : Γ P.⊢ A → Γ ⊢ A 
tmErase  : Γ P.⊢ a ∷ A → Γ ⊢ a ∷ A 
sbErase  : Γ P.⊢ γ ⇒ Δ → Γ ⊢ γ ⇒ Δ

tyEqErase  : Γ P.⊢ A ≡ⱼ B → Γ ⊢ A ≡ⱼ B
ctxEqErase : P.⊢ Γ ≡ⱼ Δ → ⊢ Γ ≡ⱼ Δ
tmEqErase  : Γ P.⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ≡ⱼ b ∷ A
sbEqErase  : Γ P.⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ

tyErase (P.tyJdg u p) = tyJdg u (tmErase p)
tyEqErase (P.tyEqJdg u p) = tyEqJdg u (tmEqErase p)
ctxErase P.CEmp = CEmp
ctxErase (P.CExt p q) = CExt (ctxErase p) (tyErase q)

tmErase (P.TmVarᶻ p) = TmVarᶻ (tyErase p)
tmErase (P.TmVarˢ p q) = TmVarˢ (tmErase p) (tyErase q)
tmErase (P.TmPi p q) = TmPi (tmErase p) (tmErase q)
tmErase (P.TmLam _ q) = TmLam (tmErase q)
tmErase (P.TmApp p q) = TmApp (tmErase p) (tmErase q)
tmErase (P.TmNat p) = TmNat (ctxErase p)
tmErase (P.TmZero p) = TmZero (ctxErase p)
tmErase (P.TmSucc p) = TmSucc (tmErase p)
tmErase (P.TmNatElim p q r s) = TmNatElim (tyErase p) (tmErase q) (tmErase r) (tmErase s)
tmErase (P.TmSubst p q) = TmSubst (tmErase p) (sbErase q)
tmErase (P.TmUniv p) = TmUniv (ctxErase p)
tmErase (P.TmCum p) = TmCum (tmErase p)
tmErase (P.TmTyConv p q) = TmTyConv (tmErase p) (tyEqErase q)

sbErase (P.SbId p) = SbId (ctxErase p)
sbErase (P.SbDropˢ p q) = SbDropˢ (sbErase p) (tyErase q)
sbErase (P.SbExt p q r) = SbExt (sbErase p) (tyErase q) (tmErase r)
sbErase (P.SbComp p q) = SbComp (sbErase p) (sbErase q)
sbErase (P.SbConv p q) = SbConv (sbErase p) (ctxEqErase q)

ctxEqErase P.CEqEmp = CEqRefl CEmp
ctxEqErase (P.CEqExt p q r s _ _ _) = CEqExt (ctxEqErase p) (tyErase q) (tyErase r) (tyEqErase s)

tmEqErase (P.TmEqSym p) = TmEqSym (tmEqErase p)
tmEqErase (P.TmEqTrans p q) = TmEqTrans (tmEqErase p) (tmEqErase q)
tmEqErase (P.TmEqLam _ q) = TmEqLam (tmEqErase q)
tmEqErase (P.TmEqPi _ q r) = TmEqPi (tmEqErase q) (tmEqErase r)
tmEqErase (P.TmEqApp p q r) = TmEqApp (tyErase p) (tmEqErase q) (tmEqErase r)
tmEqErase (P.TmEqSucc p) = TmEqSucc (tmEqErase p)
tmEqErase (P.TmEqNatElim _ q r s t) = TmEqNatElim (tyEqErase q) (tmEqErase r) (tmEqErase s) (tmEqErase t)
tmEqErase (P.TmEqSubst p q) = TmEqSubst (tmEqErase p) (sbEqErase q)
tmEqErase (P.TmEqCum p) = TmEqCum (tmEqErase p)
tmEqErase (P.TmEqConv p q) = TmEqConv (tmEqErase p) (tyEqErase q)
tmEqErase (P.TmEqSubstId p) = TmEqSubstId (tmErase p)
tmEqErase (P.TmEqSubstVarExt p q) = TmEqSubstVarExt (tmErase p) (sbErase q)
tmEqErase (P.TmEqSubstVarDrop p q) = TmEqSubstVarDrop (tmErase p) (sbErase q)
tmEqErase (P.TmEqLamSubst p q) = TmEqLamSubst (tmErase p) (sbErase q)
tmEqErase (P.TmEqPiSubst p q) = TmEqPiSubst (tmErase p) (sbErase q)
tmEqErase (P.TmEqAppSubst p q) = TmEqAppSubst (tmErase p) (sbErase q)
tmEqErase (P.TmEqNatSubst p) = TmEqNatSubst (sbErase p)
tmEqErase (P.TmEqZeroSubst p) = TmEqZeroSubst (sbErase p)
tmEqErase (P.TmEqSuccSubst p q) = TmEqSuccSubst (tmErase p) (sbErase q)
tmEqErase (P.TmEqNatElimSubst p q) = TmEqNatElimSubst (tmErase p) (sbErase q)
tmEqErase (P.TmEqSubstSubst p q r) = TmEqSubstSubst (tmErase p) (sbErase q) (sbErase r)
tmEqErase (P.TmEqUSubst p) = TmEqUSubst (sbErase p)
tmEqErase (P.TmEqPiBeta p q r) = TmEqPiBeta (tyErase p) (tmErase q) (tmErase r)
tmEqErase (P.TmEqNatElimZero p q r) = TmEqNatElimZero (tyErase p) (tmErase q) (tmErase r)
tmEqErase (P.TmEqNatElimSucc p q r s) = TmEqNatElimSucc (tyErase p) (tmErase q) (tmErase r) (tmErase s)
tmEqErase (P.TmEqPiEta p) = TmEqPiEta (tmErase p)
tmEqErase (P.TmEqNatEta p) = TmEqNatEta (tmErase p)

sbEqErase (P.SbEqSym p) = SbEqSym (sbEqErase p)
sbEqErase (P.SbEqTrans p q) = SbEqTrans (sbEqErase p) (sbEqErase q)
sbEqErase (P.SbEqExt p q r) = SbEqExt (sbEqErase p) (tyErase q) (tmEqErase r)
sbEqErase (P.SbEqComp p q) = SbEqComp (sbEqErase p) (sbEqErase q)
sbEqErase (P.SbEqConv p q) = SbEqConv (sbEqErase p) (ctxEqErase q)
sbEqErase (P.SbEqCompAssoc p q r) = SbEqCompAssoc (sbErase p) (sbErase q) (sbErase r)
sbEqErase (P.SbEqIdₗ p q) = SbEqIdₗ (sbErase p) (sbErase q)
sbEqErase (P.SbEqIdᵣ p q) = SbEqIdᵣ (sbErase p) (sbErase q)
sbEqErase (P.SbEqExtVar p) = SbEqExtVar (tmErase p)
sbEqErase (P.SbEqDropExt p q) = SbEqDropExt (sbErase p) (sbErase q)
sbEqErase (P.SbEqDropComp p q) = SbEqDropComp (sbErase p) (sbErase q)
sbEqErase (P.SbEqExtComp p q) = SbEqExtComp (sbErase p) (sbErase q)
