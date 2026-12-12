{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Conversion where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
import Otus.TwoLevel.Syntax.Typed.Presupposition.Fund as P
open import Otus.Semantics.Completeness.Relation.PER using (_~_∈_; _~_∈ᵣ_; ~-right)
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.TwoLevel.Semantics.Completeness.Relation.Env
open import Otus.Semantics.Completeness.Relation.Evaluation
import Otus.TwoLevel.Semantics.Completeness.Fundamental as Model
open import Otus.TwoLevel.Semantics.Completeness.Validity using (atType)
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Coherence
open import Otus.TwoLevel.Semantics.Soundness.Environment

open Product
open PropositionalEq
open Related
open Realizer
open GluedTm

private
  variable
    Γ Δ Ξ : Context
    a b A B : Tm _
    γ σ : Substitution
    ρ θ : Env
    v w T W′ : Dom _
    u : Universe

transportReal : ∀ {u s} {T : Dom s} {W′ v w Γ a A} → (e : T ~ W′ ∈ ⟦Univ⟧ u) → v ~ w ∈ᵣ At.El u e →
  Realizer Γ a A v T → Realizer Γ a A w W′
transportReal {u} e h (realizes p _ t) = let
    q = ~-right (⟦Univ⟧ u) e
    w~w = coherentᵣ e q (~-right (⟦El⟧ e) h)
  in realizes q w~w (Coherent.tm u p e q h t)

envRespect : ∀ {Γ ρ θ Δ σ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → GluedEnv Δ Γ σ ρ → GluedEnv Δ Γ σ θ
envRespect PEREnvEmpty (emptyEnv s) = emptyEnv s
envRespect (PEREnvExt {ι = 𝕠} e (related l r (typeEq _ p)) h) (extendEnv s tail ty a) with evalCong refl refl l ty
... | refl = extendEnv s (envRespect e tail) r (transportReal p h a)
envRespect (PEREnvExt {ι = 𝕞} e (related l r (typeEq _ p)) h) (extendEnv s tail ty a) with evalCong refl refl l ty
... | refl = extendEnv s (envRespect e tail) r (transportReal p h a)

envConvert : ⊢ Γ ≡ⱼ Δ → GluedEnv Ξ Γ σ ρ → GluedEnv Ξ Δ σ ρ
envConvert (CEqRefl _) env = env
envConvert eq@(CEqExt base _ _ AB) (extendEnv s tail ty a) with Model.validTypeEq (P.tyEqFund AB)
... | u , m with m (envMember tail)
... | related l r p with evalCong refl refl l ty
... | refl = let
    conv = tyEqSubst₁ AB (envTyped tail)
    b = transportReal p (coherentₗ (code a) p (member a)) a
  in extendEnv (SbConv s eq) (envConvert base tail) r (changeReal (tmEqRefl (typed (glued b))) conv b)

convertTerm : Γ ⊢ A ≡ⱼ B → ValidTerm Γ a A → ValidTerm Γ a B
convertTerm AB t env with t env | Model.validTypeEq (P.tyEqFund AB)
... | instanceTm ty tm a | u , m with m (envMember env)
... | related l r p with evalCong refl refl l ty
... | refl = let b = transportReal p (coherentₗ (code a) p (member a)) a
  in instanceTm r tm (changeReal (tmEqRefl (typed (glued b))) (tyEqSubst₁ AB (envTyped env)) b)

equalTerm : Γ ⊢ a ≡ⱼ b ∷ A → ValidTerm Γ a A → ValidTerm Γ b A
equalTerm eq f env with f env | Model.validTermEq (P.tmEqFund eq)
... | instanceTm T a t | u , m with m (envMember env)
... | atType (related l r p) (related a′ b h) with evalCong refl refl l T | evalCong refl refl a′ a
... | refl | refl with evalCong refl refl r T
... | refl = let
    b′ = transportReal p h t
    q = tmEqSubst₁ eq (envTyped env)
  in instanceTm T b (changeReal q (tyEqRefl (tmEqWfTy q)) b′)

equalSub : Γ ⊢ γ ≡ⱼ σ ⇒ Δ → ValidSub Γ γ Δ → ValidSub Γ σ Δ
equalSub eq f env with f env | Model.validSubEq (P.sbEqFund eq) (envMember env)
... | θ , run , s | related l r p with evalSbCong refl refl l run
... | refl = _ , r , envChange (sbEqComp₁ eq (envTyped env)) (envRespect p s)

contextType : ⊢ Γ ≡ⱼ Δ → ValidType Γ A → ValidType Δ A
contextType eq f env = f (envConvert (ctxEqSym eq) env)
