{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Rules.Subst where

open import Otus.Utils
open import Otus.Syntax
import Otus.Syntax.Typed.Properties.Reason as Reason
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Rules.Subst using (weakenDrop)
open import Otus.Semantics.Soundness.Relation
open import Otus.Semantics.Soundness.Stability using (typeChange)
open import Otus.Semantics.Soundness.Environment
open import Otus.Semantics.Soundness.Conversion

open Product
open PropositionalEq
open GluedTm
open Realizer

private
  variable
    Γ Δ Ξ : Context
    γ δ σ : Substitution
    A B a : Term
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
... | θ , s , tail | instanceTm (ETmSubst s′ ty) tm val with evalSbCong refl refl s s′
... | refl = let
    eq = tyEqSubstSubst A g (envTyped env)
    t = changeReal (tmEqRefl (typed (glued val))) eq val
  in _ , ESbExt s tm , envChange (SbEqSym (SbEqExtComp (SbExt g A a) (envTyped env))) (envExtend tail A ty t)

termSub : Δ ⊢ a ∷ A → Γ ⊢ γ ⇒ Δ → ValidTerm Δ a A → ValidSub Γ γ Δ → ValidTerm Γ (a [ γ ]ₑ) (A [ γ ]ₑ)
termSub a g va vg env = let
    θ , s , tail = vg env
    instanceTm ty tm val = va tail
    eq = TmEqSym (TmEqSubstSubst a g (envTyped env))
    types = tyEqSym (tyEqSubstSubst (tmWfTy a) g (envTyped env))
  in instanceTm (ETmSubst s ty) (ETmSubst s tm) (changeReal eq types val)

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

sectionComp : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Γ ⊢ a ∷ A → Δ ⊢ (idₛ ◀ a) ∘ σ ≡ⱼ σ ◀ a [ σ ]ₑ ⇒ Γ ◁ A
sectionComp s A a = let
    id = SbId (tyWfCtx A)
    tails = SbEqIdₗ id s
    arg = tmTyConv' (TmSubst a s) (tyEqSubst₂ A (SbComp id s) tails)
  in SbEqTrans (SbEqExtComp (section A a) s) (sbEqExt₁ tails A arg)

liftPair : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Ξ ⊢ δ ⇒ Δ → Ξ ⊢ a ∷ A [ σ ]ₑ [ δ ]ₑ →
  Ξ ⊢ lift σ ∘ δ ◀ a ≡ⱼ (σ ∘ δ) ◀ a ⇒ Γ ◁ A
liftPair s A d a = let
    As = tySubst A s
    ext = SbExt d As a
    wk = display As
    tails = SbEqTrans (SbEqCompAssoc s wk ext) (sbEqComp₂ s (SbEqDropExt wk ext))
    arg = TmEqConv (TmEqSubstVarExt (TmVarᶻ As) ext) (tyEq3Sb A s wk ext)
  in SbEqTrans (SbEqExtComp (liftSb s A) ext) (SbEqExt tails A arg)

familySubst : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Γ ◁ A ⊢ B → Ξ ⊢ δ ⇒ Δ → Ξ ⊢ a ∷ A [ σ ]ₑ [ δ ]ₑ →
  Ξ ⊢ B [ lift σ ]ₑ [ δ ◀ a ]ₑ ≡ⱼ B [ (σ ∘ δ) ◀ a ]ₑ
familySubst {σ = σ} {B = B} {Ξ = Ξ} {δ = δ} {a = a} Δ⊢σ⇒Γ Γ⊢A Γ◁A⊢B Ξ⊢δ⇒Δ Ξ⊢a∷Aσδ = let
    open Reason.TyEqReason
    liftσ = liftSb Δ⊢σ⇒Γ Γ⊢A
    δ◀a = SbExt Ξ⊢δ⇒Δ (tySubst Γ⊢A Δ⊢σ⇒Γ) Ξ⊢a∷Aσδ
    liftσ∘δ◀a≡σ∘δ◀a = liftPair Δ⊢σ⇒Γ Γ⊢A Ξ⊢δ⇒Δ Ξ⊢a∷Aσδ
  in Ξ ⊢begin-ty
       B [ lift σ ]ₑ [ δ ◀ a ]ₑ
     ty-≡⟨ tyEqSubstSubst Γ◁A⊢B liftσ δ◀a ⟩
       B [ lift σ ∘ (δ ◀ a) ]ₑ
     ty-≡⟨ tyEqSubst₂ Γ◁A⊢B (SbComp liftσ δ◀a) liftσ∘δ◀a≡σ∘δ◀a ⟩∣
       B [ (σ ∘ δ) ◀ a ]ₑ ∎

sectionSubst : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ a ∷ A →
  Δ ⊢ B [ idₛ ◀ a ]ₑ [ σ ]ₑ ≡ⱼ B [ σ ◀ a [ σ ]ₑ ]ₑ
sectionSubst {Δ} {σ} {B = B} {a = a} Δ⊢σ⇒Γ Γ⊢A Γ◁A⊢B Γ⊢a∷A = let
    open Reason.TyEqReason
    Γ⊢id◀a⇒Γ◁A = section Γ⊢A Γ⊢a∷A
    Δ⊢section∘σ = SbComp Γ⊢id◀a⇒Γ◁A Δ⊢σ⇒Γ
  in Δ ⊢begin-ty
       B [ idₛ ◀ a ]ₑ [ σ ]ₑ
     ty-≡⟨ tyEqSubstSubst Γ◁A⊢B Γ⊢id◀a⇒Γ◁A Δ⊢σ⇒Γ ⟩
       B [ (idₛ ◀ a) ∘ σ ]ₑ
     ty-≡⟨ tyEqSubst₂ Γ◁A⊢B Δ⊢section∘σ (sectionComp Δ⊢σ⇒Γ Γ⊢A Γ⊢a∷A) ⟩∣
       B [ σ ◀ a [ σ ]ₑ ]ₑ ∎

instantiateLift : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Δ ⊢ a ∷ A [ σ ]ₑ → Δ ⊢ lift σ ∘ idₛ ◀ a ≡ⱼ σ ◀ a ⇒ Γ ◁ A
instantiateLift s A a = let
    As = tySubst A s
    id = SbId (tmWfCtx a)
    ai = tmTyConv' a (tyEqSubstId As)
    tails = SbEqIdᵣ s id
    arg = tmTyConv' a (tyEqSubst₂ A (SbComp s id) tails)
  in SbEqTrans (liftPair s A id ai) (sbEqExt₁ tails A arg)

instantiateFamily : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Γ ◁ A ⊢ B → Δ ⊢ a ∷ A [ σ ]ₑ →
  Δ ⊢ B [ lift σ ]ₑ [ idₛ ◀ a ]ₑ ≡ⱼ B [ σ ◀ a ]ₑ
instantiateFamily {Δ} {σ} {B = B} {a = a} Δ⊢σ⇒Γ Γ⊢A Γ◁A⊢B Δ⊢a∷Aσ = let
    open Reason.TyEqReason
    liftσ = liftSb Δ⊢σ⇒Γ Γ⊢A
    Δ⊢id◀a⇒Δ◁Aσ = section (tySubst Γ⊢A Δ⊢σ⇒Γ) Δ⊢a∷Aσ
    Δ⊢liftσ∘section = SbComp liftσ Δ⊢id◀a⇒Δ◁Aσ
  in Δ ⊢begin-ty
       B [ lift σ ]ₑ [ idₛ ◀ a ]ₑ
     ty-≡⟨ tyEqSubstSubst Γ◁A⊢B liftσ Δ⊢id◀a⇒Δ◁Aσ ⟩
       B [ lift σ ∘ (idₛ ◀ a) ]ₑ
     ty-≡⟨ tyEqSubst₂ Γ◁A⊢B Δ⊢liftσ∘section (instantiateLift Δ⊢σ⇒Γ Γ⊢A Δ⊢a∷Aσ) ⟩∣
       B [ σ ◀ a ]ₑ ∎

typeSub : Δ ⊢ A → Γ ⊢ γ ⇒ Δ → ValidType Δ A → ValidSub Γ γ Δ → ValidType Γ (A [ γ ]ₑ)
typeSub A g va vg env = let
    θ , s , tail = vg env
    instanceTy ty p t = va tail
  in instanceTy (ETmSubst s ty) p (typeChange p (tyEqSym (tyEqSubstSubst A g (envTyped env))) t)

subLift : Γ ⊢ γ ⇒ Δ → Δ ⊢ A → ValidSub Γ γ Δ → ValidType Δ A → ValidSub (Γ ◁ (A [ γ ]ₑ)) (lift γ) (Δ ◁ A)
subLift g A vg va = let
    Ag = tySubst A g
    wk = display Ag
    vw = subDrop (SbId (sbWfCtx g)) Ag subId
    tail = SbComp g wk
    var = TmVarᶻ Ag
    conv = tyEqSubstSubst A g wk
  in subExt tail A (TmTyConv var conv) (subComp g wk vg vw) (convertTerm conv (varZero Ag))
