{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Rules.Subst where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.TwoLevel.Syntax.Typed.Properties.Family public
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Rules.Subst using (weakenDrop)
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Stability using (typeChange)
open import Otus.TwoLevel.Semantics.Soundness.Environment
open import Otus.TwoLevel.Semantics.Soundness.Conversion

open Product
open PropositionalEq
open GluedTm
open Realizer

private
  variable
    Γ Δ Ξ : Context
    γ δ σ : Substitution
    A B a : Tm _
    x : ℕ
    ρ θ : Env

subId : ValidSub Γ idₛ Γ
subId env = _ , ESbId , envChange (SbEqSym (SbEqIdₗ (SbId (sbWfCodomain (envTyped env))) (envTyped env))) env

subComp : Δ ⊢ δ ⇒ Ξ → Γ ⊢ γ ⇒ Δ → ValidSub Δ δ Ξ → ValidSub Γ γ Δ → ValidSub Γ (δ ∘ γ) Ξ
subComp d g validD validG env = let
    θ , s , tail = validG env
    ξ , t , full = validD tail
  in ξ , ESbComp s t , envChange (SbEqSym (SbEqCompAssoc d g (envTyped env))) full

subDrop : Γ ⊢ drop x ⇒ Δ → Γ ⊢ A → ValidSub Γ (drop x) Δ → ValidSub (Γ ◁ A) (drop (suc x)) Δ
subDrop g A valid (extendEnv s tail _ _) = let
    θ , t , env = valid tail
    assoc = SbEqCompAssoc g (display A) s
    drops = sbEqComp₁ (SbEqDropComp g (display A)) s
  in θ , weakenDrop t , envChange (SbEqTrans (SbEqSym assoc) drops) env

subExt : Γ ⊢ γ ⇒ Δ → Δ ⊢ A → Γ ⊢ a ∷ A [ γ ]ₑ → ValidSub Γ γ Δ → ValidTerm Γ a (A [ γ ]ₑ) →
  ValidSub Γ (γ ◀ a) (Δ ◁ A)
subExt g A a validG validA env with validG env | validA env
... | θ , s , tail | instanceTm (ETmSubst s′ ty) tm real′ with evalSbCong refl refl s s′
... | refl = let
    eq = tyEqSubstSubst A g (envTyped env)
    t = changeReal (tmEqRefl (typed (glued real′))) eq real′
  in _ , ESbExt s tm , envChange (SbEqSym (SbEqExtComp (SbExt g A a) (envTyped env))) (envExtend tail A ty t)

termSub : Δ ⊢ a ∷ A → Γ ⊢ γ ⇒ Δ → ValidTerm Δ a A → ValidSub Γ γ Δ → ValidTerm Γ (a [ γ ]ₑ) (A [ γ ]ₑ)
termSub a g va vg env = let
    θ , s , tail = vg env
    instanceTm ty tm real′ = va tail
    eq = TmEqSym (TmEqSubstSubst a g (envTyped env))
    types = tyEqSym (tyEqSubstSubst (tmWfTy a) g (envTyped env))
  in instanceTm (ETmSubst s ty) (ETmSubst s tm) (changeReal eq types real′)

varZero : Γ ⊢ A → ValidTerm (Γ ◁ A) (Var 0) (A [ drop 1 ]ₑ)
varZero A (extendEnv s _ ty t) = instanceTm (ETmSubst (ESbDropₛ ESbId) ty) ETmVarᶻ
  (changeReal (tmEqRefl (typed (glued t))) (tyEqSym (tyEqSubstSubst A (display A) s)) t)

varSuc : Γ ⊢ Var x ∷ A → Γ ⊢ B → ValidTerm Γ (Var x) A → ValidTerm (Γ ◁ B) (Var (suc x)) (A [ drop 1 ]ₑ)
varSuc v B pv (extendEnv s tail _ _) = let
    instanceTm ty tm t = pv tail
    d = display B
    eq = tyEqSubstSubst (tmWfTy v) d s
    shift = tmEqSubst₁ (TmEqSubstVarDrop v d) s
    vars = TmEqTrans (TmEqSym (TmEqSubstSubst v d s)) (TmEqConv shift eq)
  in instanceTm (ETmSubst (ESbDropₛ ESbId) ty) (ETmVarˢ tm _) (changeReal vars (tyEqSym eq) t)

typeSub : Δ ⊢ A → Γ ⊢ γ ⇒ Δ → ValidType Δ A → ValidSub Γ γ Δ → ValidType Γ (A [ γ ]ₑ)
typeSub A g va vg env = let
    θ , s , tail = vg env
    instanceTy ty p t = va tail
  in instanceTy (ETmSubst s ty) p (typeChange p (tyEqSym (tyEqSubstSubst A g (envTyped env))) t)

subLift : Γ ⊢ γ ⇒ Δ → Δ ⊢ A → ValidSub Γ γ Δ → ValidType Δ A → ValidSub (Γ ◁ (A [ γ ]ₑ)) (liftAt A γ) (Δ ◁ A)
subLift g A vg va = let
    Ag = tySubst A g
    wk = display Ag
    vw = subDrop (SbId (sbWfCtx g)) Ag subId
    tail = SbComp g wk
    var = TmVarᶻ Ag
    conv = tyEqSubstSubst A g wk
  in subExt tail A (TmTyConv var conv) (subComp g wk vg vw) (convertTerm conv (varZero Ag))
