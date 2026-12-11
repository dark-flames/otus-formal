{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Environment where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Univ
open import Otus.Semantics.Completeness.Relation.Env
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Soundness.Weakening
open import Otus.Semantics.Soundness.Relation
open import Otus.Semantics.Soundness.Stability
open import Otus.Semantics.Soundness.Coherence

open Product
open PropositionalEq
open GluedTy
open GluedTm

private
  variable
    Γ Δ Ξ Θ : Context
    γ δ σ σ′ : Substitution
    A B a b : Term
    v w T U : Value
    ρ θ : Env
    u : Universe
    k : ℕ

-- Pair a syntactic realizer with the PER evidence used for evaluation.
record Realizer (Γ : Context) (a A : Term) (v T : Value) : Set where
  constructor realizes
  field
    {level} : Universe
    code : PERUniv level T T
    member : At.El level code v v
    glued : RealTm code Γ a A v

open Realizer

changeReal : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ A ≡ⱼ B → Realizer Γ a A v T → Realizer Γ b B v T
changeReal eq ab (realizes p h t) = realizes p h (termChange p eq ab t)

weakenReal : Realizer Γ a A v T → (r : Wk Δ k Γ) → Realizer Δ (a [ drop k ]ₑ) (A [ drop k ]ₑ) v T
weakenReal (realizes p h t) r = realizes p h (termWeak p t r)

atCode : (p : PERUniv u T T) → Realizer Γ a A v T → RealTm p Γ a A v
atCode p (realizes {u} q h t) = Coherent.tm u q q p h t

data GluedEnv (Δ : Context) : Context → Substitution → Env → Set where
  emptyEnv : Δ ⊢ σ ⇒ ε → GluedEnv Δ ε σ []
  extendEnv : Δ ⊢ σ ⇒ Γ ◁ A → GluedEnv Δ Γ (drop 1 ∘ σ) ρ → ⟦ A ⟧ ρ ⇝ T →
    Realizer Δ (Var 0 [ σ ]ₑ) (A [ drop 1 ∘ σ ]ₑ) v T → GluedEnv Δ (Γ ◁ A) σ (ρ ++ v)

envTyped : GluedEnv Δ Γ σ ρ → Δ ⊢ σ ⇒ Γ
envTyped (emptyEnv s) = s
envTyped (extendEnv s _ _ _) = s

envMember : GluedEnv Δ Γ σ ρ → PEREnv Γ ρ ρ
envMember (emptyEnv _) = PEREnvEmpty
envMember (extendEnv _ tail ty (realizes {u} p r _)) =
  PEREnvExt (envMember tail) (related ty ty (typeEq u p)) r

envChange : Δ ⊢ σ ≡ⱼ σ′ ⇒ Γ → GluedEnv Δ Γ σ ρ → GluedEnv Δ Γ σ′ ρ
envChange eq (emptyEnv _) = emptyEnv (proj₂ (sbEqWf eq))
envChange eq (extendEnv s tail ty a) = let
    _ , A = ctxExtInversion (sbWfCodomain s)
    d = display A
    tails = sbEqComp₂ d eq
    vars = TmEqConv (tmEqSubst₂ (TmVarᶻ A) eq) (tyEqSubstSubst A d s)
    types = tyEqSubst₂ A (SbComp d s) tails
  in extendEnv (proj₂ (sbEqWf eq)) (envChange tails tail) ty (changeReal vars types a)

envWeak : GluedEnv Δ Γ σ ρ → (r : Wk Ξ k Δ) → GluedEnv Ξ Γ (σ ∘ drop k) ρ
envWeak (emptyEnv s) r = emptyEnv (SbComp s (wkSub r))
envWeak (extendEnv s tail ty a) r = let
    g = wkSub r
    _ , A = ctxExtInversion (sbWfCodomain s)
    d = display A
    tails = SbEqCompAssoc d s g
    types = tyEqTrans (tyEqSubstSubst A (SbComp d s) g) (tyEqSubst₂ A (SbComp (SbComp d s) g) tails)
    vars = tmEqConv' (TmEqSubstSubst (TmVarᶻ A) s g)
      (tyEqTrans (tyEqSubst₁ (tyEqSym (tyEqSubstSubst A d s)) g) (tyEqSubstSubst (tySubst A d) s g))
  in extendEnv (SbComp s g) (envChange tails (envWeak tail r)) ty (changeReal vars types (weakenReal a r))

envExtend : (s : GluedEnv Δ Γ σ ρ) → Γ ⊢ A → ⟦ A ⟧ ρ ⇝ T → Realizer Δ a (A [ σ ]ₑ) v T →
  GluedEnv Δ (Γ ◁ A) (σ ◀ a) (ρ ++ v)
envExtend s A ty a = let
    σ = envTyped s
    var = TmVarᶻ A
    ext = SbExt σ A (typed (glued a))
    dropExt = SbEqDropExt (display A) ext
    conv = tyEqSubst₂ A (SbComp (display A) ext) dropExt
    vars = TmEqSym (TmEqConv (TmEqSubstVarExt var ext) (tyEqTrans (tyEqSubstSubst A (display A) ext) conv))
  in extendEnv ext (envChange (SbEqSym dropExt) s) ty (changeReal vars (tyEqSym conv) a)

record TermInstance (Δ : Context) (σ : Substitution) (ρ : Env) (a A : Term) : Set where
  constructor instanceTm
  field
    {value tyValue} : Value
    evalType : ⟦ A ⟧ ρ ⇝ tyValue
    evalTerm : ⟦ a ⟧ ρ ⇝ value
    realizer : Realizer Δ (a [ σ ]ₑ) (A [ σ ]ₑ) value tyValue

record TypeInstance (Δ : Context) (σ : Substitution) (ρ : Env) (A : Type) : Set where
  constructor instanceTy
  field
    {tyValue} : Value
    {level} : Universe
    evalType : ⟦ A ⟧ ρ ⇝ tyValue
    code : PERUniv level tyValue tyValue
    realType : RealTy code Δ (A [ σ ]ₑ)

ValidTerm : Context → Term → Type → Set
ValidTerm Γ a A = ∀ {Δ σ ρ} → GluedEnv Δ Γ σ ρ → TermInstance Δ σ ρ a A

ValidType : Context → Type → Set
ValidType Γ A = ∀ {Δ σ ρ} → GluedEnv Δ Γ σ ρ → TypeInstance Δ σ ρ A

ValidSub : Context → Substitution → Context → Set
ValidSub Γ γ Δ = ∀ {Ξ σ ρ} → GluedEnv Ξ Γ σ ρ →
  Σ[ θ ∈ Env ] ⟦ γ ⟧ˢ ρ ⇝ θ × GluedEnv Ξ Δ (γ ∘ σ) θ

typeOf : ValidTerm Γ a A → ValidType Γ A
typeOf f env = let instanceTm ty _ (realizes p _ t) = f env in instanceTy ty p (gluedType t)

universeData : ∀ {l} (p : PERUniv l (VUniv u) U) → RealTm p Γ a A v →
  Σ[ q ∈ PERUniv u v v ] RealTy q Γ a
universeData (Layer.PERUnivUniv lt) t = let q , real = termData t in q , fromLower lt q real

decode : ValidTerm Γ A (Univ u) → ValidType Γ A
decode f env with f env
... | instanceTm ETmUniv a (realizes p _ t) = let q , real = universeData p t in instanceTy a q real

open import Otus.Semantics.Soundness.Reflection
open import Otus.Semantics.Completeness.Relation.Interpretation
open import Otus.Semantics.Completeness.Relation.Neutral
open import Otus.Semantics.Completeness.Relation.PER

ValidCtx : Context → Set
ValidCtx Γ = Σ[ ρ ∈ Env ] ↑ Γ ⇝ ρ × ∥ ρ ∥≡ ctxLength Γ × GluedEnv Γ Γ idₛ ρ

empty : ValidCtx ε
empty = [] , ECEmpty , ESEmpty , emptyEnv (SbId CEmp)

extend : ValidCtx Γ → Γ ⊢ A → ValidType Γ A → ValidCtx (Γ ◁ A)
extend {Γ} (ρ , ctx , len , env) A tp = let
    wk₁ = wkExt (wkId (tyWfCtx A)) A
    tail = envChange (SbEqIdₗ (SbId (tyWfCtx A)) (display A)) (envWeak env wk₁)
    instanceTy {T} {u} ty p t = tp tail
    var = TmVarᶻ A
    fresh : NVar (ctxLength Γ) ~ NVar (ctxLength Γ) ∈ Ne
    fresh = λ k → _ , RbNVar , RbNVar
    h = Readback.reflectNe u p fresh
    value = realizes p h (reflect p fresh var t (freshNeutral A))
  in _ , ECExt ctx ty len , ESExt len , envChange (SbEqExtVar var) (envExtend tail A ty value)

readInstance : Γ ⊢ a ∷ A → ValidCtx Γ → ValidTerm Γ a A → Nbe Γ A a b → Γ ⊢ a ≡ⱼ b ∷ A
readInstance a (_ , ctx , len , env) p (nbe ctx′ len′ ty′ tm′ rb) with p env
... | instanceTm ty tm (realizes _ _ t) = let
    envEq = evalCtxCong refl ctx′ ctx
    vEq = evalCong refl envEq tm′ tm
    TEq = evalCong refl envEq ty′ ty
    align : ∀ {q q′ k k′ b} → q ≡ q′ → k ≡ k′ → ⌈ q ⌉ k ≡ᵣ b → ⌈ q′ ⌉ k′ ≡ᵣ b
    align = λ { refl refl r → r }
    eq = readAt (typed t) (termReadback t) (align (cong₂ ↓_∷_ vEq TEq) (envLenCong envEq len′ len) rb)
  in TmEqTrans (TmEqSym (TmEqSubstId a)) (TmEqConv eq (tyEqSubstId (tmWfTy a)))

readTypeInstance : Γ ⊢ A → ValidCtx Γ → ValidType Γ A → NbeTy Γ A B → Γ ⊢ A ≡ⱼ B
readTypeInstance A (_ , ctx , len , env) p (nbeTy ctx′ len′ ty′ rb) with p env
... | instanceTy ty _ t = let
    envEq = evalCtxCong refl ctx′ ctx
    align : ∀ {v w k k′ b} → v ≡ w → k ≡ k′ → ⌈ v ⌉ᵗʸ k ≡ᵣ b → ⌈ w ⌉ᵗʸ k′ ≡ᵣ b
    align = λ { refl refl r → r }
    eq = readTyAt (formed t) (quoteType t) (align (evalCong refl envEq ty′ ty) (envLenCong envEq len′ len) rb)
  in tyEqTrans (tyEqSym (tyEqSubstId A)) eq

instanceTypeAt : TypeInstance Δ σ ρ A → ⟦ A ⟧ ρ ⇝ T → (p : PERUniv u T U) → RealTy p Δ (A [ σ ]ₑ)
instanceTypeAt (instanceTy {level = l} run q t) run′ p with evalCong refl refl run run′
... | refl = Coherent.ty l q q p t

instanceRealAt : TermInstance Δ σ ρ a A → ⟦ a ⟧ ρ ⇝ v → ⟦ A ⟧ ρ ⇝ T → (p : PERUniv u T U) →
  RealTm p Δ (a [ σ ]ₑ) (A [ σ ]ₑ) v
instanceRealAt (instanceTm ty tm (realizes {l} q h t)) tm′ ty′ p with evalCong refl refl tm tm′ | evalCong refl refl ty ty′
... | refl | refl = Coherent.tm l q q p h t

realizesAt : (p : PERUniv u T U) → At.El u p v v → RealTm p Γ a A v → Realizer Γ a A v T
realizesAt {u} p h t = let q = UnivProperties.transTy u p (UnivProperties.symTy u p)
                           self = coherentₗ p q h
  in realizes q self (Coherent.tm u p q q self t)
