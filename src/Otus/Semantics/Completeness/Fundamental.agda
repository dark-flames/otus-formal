{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Fundamental where

open import Otus.Utils
open import Otus.Syntax.Untyped
import Otus.Syntax.Typed.Presupposition.Base as P
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Completeness.Validity
open import Otus.Semantics.Completeness.Rules.Pi
open import Otus.Semantics.Completeness.Rules.Nat
open import Otus.Semantics.Completeness.Rules.Subst
open import Otus.Semantics.Completeness.Rules.Computation

open Product
open Related

private
  variable
    Γ Δ : Context
    A B a b c T : Term
    γ δ : Substitution
    u : Universe

  validCum : Γ ⊨ A ≡ B ∷ Univ u → Γ ⊨ A ≡ B ∷ Univ (lsuc u)
  validCum {u = u} (_ , p) = lsuc (lsuc u) , λ env →
    asTerms (raiseAt (⊆-lsucᵣ ⊆-refl) (asTypes (p env)))

validCtx : P.⊢ Γ → ⊨ Γ
validType : Γ P.⊢ A → Γ ⊨ A ≡ A
validTerm : Γ P.⊢ a ∷ A → Γ ⊨ a ≡ a ∷ A
validSub : Γ P.⊢ γ ⇒ Δ → Γ ⊨ γ ≡ γ ⇒ Δ
validCtxEq : P.⊢ Γ ≡ⱼ Δ → ⊨ Γ ≡ Δ
validTypeEq : Γ P.⊢ A ≡ⱼ B → Γ ⊨ A ≡ B
validTermEq : Γ P.⊢ a ≡ⱼ b ∷ A → Γ ⊨ a ≡ b ∷ A
validSubEq : Γ P.⊢ γ ≡ⱼ δ ⇒ Δ → Γ ⊨ γ ≡ δ ⇒ Δ

private
  -- The eliminator may have been assigned a new type by cumulativity or conversion.
  elimSub : Δ P.⊢ NatElim A a b c ∷ T → Γ ⊨ γ ≡ γ ⇒ Δ →
    Γ ⊨ NatElim A a b c [ γ ]ₑ ≡ NatElim (A [ lift γ ]ₑ) (a [ γ ]ₑ) (b [ lift (lift γ) ]ₑ) (c [ γ ]ₑ)
      ∷ A [ idₛ ◀ c ]ₑ [ γ ]ₑ

validCtx P.CEmp = ctxValid [] zero ECEmpty ESEmpty PEREnvEmpty
validCtx (P.CExt p q) = validCtxExt (validCtx p) (validType q)
validType (P.tyJdg u q) = u , λ env → asTypes (proj₂ (validTerm q) env)
validTypeEq (P.tyEqJdg u q) = u , λ env → asTypes (proj₂ (validTermEq q) env)

validTerm (P.TmVarᶻ p) = validVarZero (validType p)
validTerm (P.TmVarˢ p _) = validVarSuc (validTerm p)
validTerm (P.TmPi p q) = validPi (validTerm p) (validTerm q)
validTerm (P.TmLam p q) = validLam (validType p) (validTerm q)
validTerm (P.TmApp p q) = validApp (validTerm p) (validTerm q)
validTerm (P.TmNat _) = lsuc univ₀ , λ env → asTerms natTypes
validTerm (P.TmZero _) = validZero
validTerm (P.TmSucc p) = validSucc (validTerm p)
validTerm (P.TmNatElim p z s n) = validNatElim (validType p) (validTerm z) (validTerm s) (validTerm n)
validTerm (P.TmSubst p g) = tmSubst (validTerm p) (validSub g)
validTerm (P.TmUniv {u = u} _) = lsuc (lsuc u) , λ env → asTerms (univTypes u)
validTerm (P.TmCum p) = validCum (validTerm p)
validTerm (P.TmTyConv p q) = validConv (validTerm p) (validTypeEq q)

validSub (P.SbId _) = sbId
validSub (P.SbDropˢ p _) = sbDrop (validSub p)
validSub (P.SbExt g p q) = sbExt (validSub g) (validType p) (validTerm q)
validSub (P.SbComp d g) = sbComp (validSub d) (validSub g)
validSub (P.SbConv g q) = sbConv (validSub g) (validCtxEq q)

validCtxEq P.CEqEmp = (λ env → env) , (λ env → env)
validCtxEq (P.CEqExt p _ _ q _ _ r) = let u , eq = validTypeEq r
  in ctxExt (validCtxEq p) (validTypeEq q) (u , λ env → symTypes (eq (envSym env)))

validTermEq (P.TmEqSym p) = validSym (validTermEq p)
validTermEq (P.TmEqTrans p q) = validTrans (validTermEq p) (validTermEq q)
validTermEq (P.TmEqLam p q) = validLam (validType p) (validTermEq q)
validTermEq (P.TmEqPi _ p q) = validPi (validTermEq p) (validTermEq q)
validTermEq (P.TmEqApp _ p q) = validApp (validTermEq p) (validTermEq q)
validTermEq (P.TmEqSucc p) = validSucc (validTermEq p)
validTermEq (P.TmEqNatElim _ p z s n) = validNatElim (validTypeEq p) (validTermEq z) (validTermEq s) (validTermEq n)
validTermEq (P.TmEqSubst p g) = tmSubst (validTermEq p) (validSubEq g)
validTermEq (P.TmEqCum p) = validCum (validTermEq p)
validTermEq (P.TmEqConv p q) = validConv (validTermEq p) (validTypeEq q)
validTermEq (P.TmEqSubstId p) = tmSubstId (validTerm p)
validTermEq (P.TmEqSubstVarExt p g) =
  mapRight (λ { (ETmSubst (ESbExt _ a) ETmVarᶻ) → a }) (tmSubst (validTerm p) (validSub g))
validTermEq (P.TmEqSubstVarDrop p g) =
  mapRight (λ { (ETmSubst g t) → varDrop g t }) (tmSubst (validTerm p) (validSub g))
validTermEq (P.TmEqLamSubst p g) = lamSubst (validTerm p) (validSub g)
validTermEq (P.TmEqPiSubst p g) = piSubst (validTerm p) (validSub g)
validTermEq (P.TmEqAppSubst p g) =
  mapRight (λ { (ETmSubst g (ETmApp f a r)) → ETmApp (ETmSubst g f) (ETmSubst g a) r })
           (tmSubst (validTerm p) (validSub g))
validTermEq (P.TmEqNatSubst g) = lsuc univ₀ , λ env → let s = validSub g env
  in asTerms (related (ETmSubst (runₗ s) ETmNat) ETmNat Layer.PERUnivNat)
validTermEq (P.TmEqZeroSubst g) = univ₀ , λ env → let s = validSub g env
  in atType natTypes (related (ETmSubst (runₗ s) ETmZero) ETmZero PERZero)
validTermEq (P.TmEqSuccSubst p g) = succSubst (validTerm p) (validSub g)
validTermEq (P.TmEqNatElimSubst p g) = elimSub p (validSub g)
validTermEq (P.TmEqSubstSubst p d g) = tmSubstSubst (validTerm p) (validSub d) (validSub g)
validTermEq (P.TmEqUSubst {u = univ i} g) = lsuc (lsuc (univ i)) , λ env → let s = validSub g env
  in asTerms (related (ETmSubst (runₗ s) ETmUniv) ETmUniv (U-in-U i))
validTermEq (P.TmEqPiBeta p q a) = piBeta (validType p) (validTerm q) (validTerm a)
validTermEq (P.TmEqNatElimZero p z s) = natBetaZero (validType p) (validTerm z) (validTerm s)
validTermEq (P.TmEqNatElimSucc p z s n) = natBetaSucc (validType p) (validTerm z) (validTerm s) (validTerm n)
validTermEq (P.TmEqPiEta p) = piEta (validTerm p)
validTermEq (P.TmEqNatEta p) = validNatEta (validTerm p)

elimSub (P.TmNatElim p z s n) g = natElimSubst (validType p) (validTerm z) (validTerm s) (validTerm n) g
elimSub (P.TmCum p) = elimSub p
elimSub (P.TmTyConv p _) = elimSub p

validSubEq (P.SbEqSym p) = sbSym (validSubEq p)
validSubEq (P.SbEqTrans p q) = sbTrans (validSubEq p) (validSubEq q)
validSubEq (P.SbEqExt g p q) = sbExt (validSubEq g) (validType p) (validTermEq q)
validSubEq (P.SbEqComp d g) = sbComp (validSubEq d) (validSubEq g)
validSubEq (P.SbEqConv g q) = sbConv (validSubEq g) (validCtxEq q)
validSubEq (P.SbEqCompAssoc x d g) = sbAssoc (validSub x) (validSub d) (validSub g)
validSubEq (P.SbEqIdₗ d g) = sbIdₗ (validSub d) (validSub g)
validSubEq (P.SbEqIdᵣ d g) = sbIdᵣ (validSub d) (validSub g)
validSubEq (P.SbEqExtVar p) = sbExtVar (validTerm p)
validSubEq (P.SbEqDropExt d g) = sbDropExt (validSub d) (validSub g)
validSubEq (P.SbEqDropComp d g) = sbDropComp (validSub d) (validSub g)
validSubEq (P.SbEqExtComp d g) = sbExtComp (validSub d) (validSub g)
