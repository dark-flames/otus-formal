{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Environment where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.TwoLevel.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.TwoLevel.Semantics.Completeness.Relation.Env
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Soundness.Weakening
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Stability
open import Otus.TwoLevel.Semantics.Soundness.Coherence

open Product
open PropositionalEq
open GluedTy
open GluedTm

private
  variable
    Γ Δ Ξ Θ : Context
    γ δ σ σ′ : Substitution
    A B a b : Tm _
    v w T W′ : Dom _
    ρ θ : Env
    u : Universe
    k : ℕ

-- Pair a syntactic realizer with the PER evidence used for evaluation.
record Realizer {s : Sort} (Γ : Context) (a A : Tm s) (v T : Dom s) : Set where
  constructor realizes
  field
    {level} : Universe
    code : T ~ T ∈ ⟦Univ⟧ level
    member : v ~ v ∈ᵣ At.El level code
    glued : RealTm code Γ a A v

open Realizer

changeReal : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ A ≡ⱼ B → Realizer Γ a A v T → Realizer Γ b B v T
changeReal eq ab (realizes p h t) = realizes p h (termChange p eq ab t)

weakenReal : Realizer Γ a A v T → (r : Wk Δ k Γ) → Realizer Δ (a [ drop k ]ₑ) (A [ drop k ]ₑ) v T
weakenReal (realizes p h t) r = realizes p h (termWeak p t r)

atCode : ∀ {u s} {T : Dom s} {Γ a A v} → (p : T ~ T ∈ ⟦Univ⟧ u) → Realizer Γ a A v T → RealTm p Γ a A v
atCode p (realizes {u} q h t) = Coherent.tm u q q p h t

data GluedEnv (Δ : Context) : Context → Substitution → Env → Set where
  emptyEnv : Δ ⊢ σ ⇒ ε → GluedEnv Δ ε σ []
  extendEnv : Δ ⊢ σ ⇒ Γ ◁ A → GluedEnv Δ Γ (drop 1 ∘ σ) ρ → ⟦ A ⟧ ρ ⇝ T →
    Realizer Δ (Var 0 [ σ ]ₑ) (A [ drop 1 ∘ σ ]ₑ) v T → GluedEnv Δ (Γ ◁ A) σ (ρ ++ v)

envTyped : GluedEnv Δ Γ σ ρ → Δ ⊢ σ ⇒ Γ
envTyped (emptyEnv s) = s
envTyped (extendEnv s _ _ _) = s

envMember : GluedEnv Δ Γ σ ρ → ρ ~ ρ ∈ ⟦Ctx⟧ Γ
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

-- ValidTerm takes the top row of this diagram to the bottom row.
-- The horizontal lines are relations between syntax and semantics.
--
--               σ ───────── GluedEnv Δ Γ ───────── ρ
--               │                                  │
--    substitute ↓                                  ↓ evaluate
--     a [ σ ]ₑ ∷ A [ σ ]ₑ ─── Realizer Δ ─── (value, tyValue)
--
-- A TermInstance packages the two evaluations on the right together
-- with the realizer relating their results to the substituted syntax.
record TermInstance {s : Sort} (Δ : Context) (σ : Substitution) (ρ : Env) (a A : Tm s) : Set where
  constructor instanceTm
  field
    {value tyValue} : Dom s
    evalType : ⟦ A ⟧ ρ ⇝ tyValue
    evalTerm : ⟦ a ⟧ ρ ⇝ value
    realizer : Realizer Δ (a [ σ ]ₑ) (A [ σ ]ₑ) value tyValue

record TypeInstance {s : Sort} (Δ : Context) (σ : Substitution) (ρ : Env) (A : Tm s) : Set where
  constructor instanceTy
  field
    {tyValue} : Dom s
    {level} : Universe
    evalType : ⟦ A ⟧ ρ ⇝ tyValue
    code : tyValue ~ tyValue ∈ ⟦Univ⟧ level
    realType : RealTy code Δ (A [ σ ]ₑ)

ValidTerm : ∀ {s} → Context → Tm s → Tm s → Set
ValidTerm Γ a A = ∀ {Δ σ ρ} → GluedEnv Δ Γ σ ρ → TermInstance Δ σ ρ a A

ValidType : ∀ {s} → Context → Tm s → Set
ValidType Γ A = ∀ {Δ σ ρ} → GluedEnv Δ Γ σ ρ → TypeInstance Δ σ ρ A

ValidSub : Context → Substitution → Context → Set
ValidSub Γ γ Δ = ∀ {Ξ σ ρ} → GluedEnv Ξ Γ σ ρ →
  Σ[ θ ∈ Env ] ⟦ γ ⟧ˢ ρ ⇝ θ × GluedEnv Ξ Δ (γ ∘ σ) θ

typeOf : ValidTerm Γ a A → ValidType Γ A
typeOf f env = let instanceTm ty _ (realizes p _ t) = f env in instanceTy ty p (gluedType t)

universeData : ∀ {l} (p : VUniv u ~ W′ ∈ ⟦Univ⟧ l) → RealTm p Γ a A v →
  Σ[ q ∈ v ~ v ∈ ⟦Univ⟧ u ] RealTy q Γ a
universeData (Layer.PERUnivUniv lt) t = let q , real = termData t in q , fromLower lt q real

decode : ValidTerm Γ A (Univ u) → ValidType Γ A
decode f env with f env
... | instanceTm ETmUniv a (realizes p _ t) = let q , real = universeData p t in instanceTy a q real

open import Otus.TwoLevel.Semantics.Soundness.Reflection
open import Otus.TwoLevel.Semantics.Completeness.Relation.Interpretation
open import Otus.TwoLevel.Semantics.Completeness.Relation.Neutral

ValidCtx : Context → Set
ValidCtx Γ = Σ[ ρ ∈ Env ] ↑ Γ ⇝ ρ × ∥ ρ ∥≡ ctxLength Γ × GluedEnv Γ Γ idₛ ρ

pattern ctxInstance ρ ↑Γ⇝ρ ∥ρ∥≡∥Γ∥ id~ρ = ρ , ↑Γ⇝ρ , ∥ρ∥≡∥Γ∥ , id~ρ

empty : ValidCtx ε
empty = ctxInstance [] ECEmpty ESEmpty (emptyEnv (SbId CEmp))

extend : ValidCtx Γ → Γ ⊢ A → ValidType Γ A → ValidCtx (Γ ◁ A)
extend {Γ} (ctxInstance ρ ↑Γ⇝ρ ∥ρ∥≡∥Γ∥ id~ρ) Γ⊢A Γ⊨A = let
    ⊢Γ = tyWfCtx Γ⊢A
    wk₁ = wkExt (wkId ⊢Γ) Γ⊢A
    drop1~ρ = envChange (SbEqIdₗ (SbId ⊢Γ) (display Γ⊢A)) (envWeak id~ρ wk₁)
    instanceTy {T} {u} ⟦A⟧⇝T T~T realA = Γ⊨A drop1~ρ
    Γ◁A⊢Var0 = TmVarᶻ Γ⊢A
    var~var = varNe (ctxLength Γ)
    realVar = realizes T~T (Readback.reflectNe u T~T var~var)
      (reflect T~T var~var Γ◁A⊢Var0 realA (freshNeutral Γ⊢A))
    id~ρ′ = envChange (SbEqExtVar Γ◁A⊢Var0) (envExtend drop1~ρ Γ⊢A ⟦A⟧⇝T realVar)
  in ctxInstance _ (ECExt ↑Γ⇝ρ ⟦A⟧⇝T ∥ρ∥≡∥Γ∥) (ESExt ∥ρ∥≡∥Γ∥) id~ρ′

-- The supplied NbE derivation gives the top row. Instantiating validity
-- at idₛ gives the evaluations in the bottom row and a realizer for v.
--
--    θ ─── evaluate a, A ──→ (w, W′) ─── read at x ─────→ b
--    ≡                         ≡                         ║
--    ρ ─── evaluate a, A ──→ (v, T) ─── read at ∥Γ∥ ───→ b
--
-- Determinism gives the vertical equalities and x ≡ ∥Γ∥ in Agda.
-- After transport, readAt gives a [ idₛ ]ₑ ≡ⱼ b at A [ idₛ ]ₑ.
-- readTmId removes the identity substitution from the judgment.
readInstance : Γ ⊢ a ∷ A → ValidCtx Γ → ValidTerm Γ a A → Γ ⊢ a ∷ A ⇓ b → Γ ⊢ a ≡ⱼ b ∷ A
readInstance {b = b} Γ⊢a∷A (ctxInstance ρ ↑Γ⇝ρ ∥ρ∥≡∥Γ∥ id~ρ) Γ⊨a∷A
             (nbe ↑Γ⇝θ ∥θ∥≡x ⟦A⟧θ⇝U ⟦a⟧θ⇝w ⌈w⌉≡b) with Γ⊨a∷A id~ρ
...| instanceTm ⟦A⟧ρ⇝T ⟦a⟧ρ⇝v (realizes _ _ real-a) = let
    θ≡ρ = evalCtxCong refl ↑Γ⇝θ ↑Γ⇝ρ
    x≡∥Γ∥ = envLenCong θ≡ρ ∥θ∥≡x ∥ρ∥≡∥Γ∥
    w≡v = evalCong refl θ≡ρ ⟦a⟧θ⇝w ⟦a⟧ρ⇝v
    W′≡T = evalCong refl θ≡ρ ⟦A⟧θ⇝U ⟦A⟧ρ⇝T
    ⌈v⌉≡b = subst₂ (λ q k → ⌈ q ⌉ k ≡ᵣ b) (cong₂ ↓_∷_ w≡v W′≡T) x≡∥Γ∥ ⌈w⌉≡b
  in readTmId Γ⊢a∷A (readAt (typed real-a) (termReadback real-a) ⌈v⌉≡b)

readTypeInstance : Γ ⊢ A → ValidCtx Γ → ValidType Γ A → Γ ⊢ A ⇓ᵗʸ B → Γ ⊢ A ≡ⱼ B
readTypeInstance {B = B} Γ⊢A (ctxInstance ρ ↑Γ⇝ρ ∥ρ∥≡∥Γ∥ id~ρ) Γ⊨A
                 (nbeTy ↑Γ⇝θ ∥θ∥≡x ⟦A⟧θ⇝U ⌈U⌉≡B) with Γ⊨A id~ρ
...| instanceTy ⟦A⟧ρ⇝T _ realA = let
    θ≡ρ = evalCtxCong refl ↑Γ⇝θ ↑Γ⇝ρ
    x≡∥Γ∥ = envLenCong θ≡ρ ∥θ∥≡x ∥ρ∥≡∥Γ∥
    W′≡T = evalCong refl θ≡ρ ⟦A⟧θ⇝U ⟦A⟧ρ⇝T
    ⌈T⌉≡B = subst₂ (λ T k → ⌈ T ⌉ᵗʸ k ≡ᵣ B) W′≡T x≡∥Γ∥ ⌈U⌉≡B
  in readTyId Γ⊢A (readTyAt (formed realA) (quoteType realA) ⌈T⌉≡B)

instanceTypeAt : ∀ {Δ σ ρ s} {A : Tm s} {T u W′} → TypeInstance Δ σ ρ A → ⟦ A ⟧ ρ ⇝ T →
  (p : T ~ W′ ∈ ⟦Univ⟧ u) → RealTy p Δ (A [ σ ]ₑ)
instanceTypeAt (instanceTy {level = l} run q t) run′ p with evalCong refl refl run run′
... | refl = Coherent.ty l q q p t

instanceRealAt : ∀ {Δ σ ρ s} {a A : Tm s} {v T u W′} → TermInstance Δ σ ρ a A → ⟦ a ⟧ ρ ⇝ v →
  ⟦ A ⟧ ρ ⇝ T → (p : T ~ W′ ∈ ⟦Univ⟧ u) →
  RealTm p Δ (a [ σ ]ₑ) (A [ σ ]ₑ) v
instanceRealAt (instanceTm ty tm (realizes {l} q h t)) tm′ ty′ p with evalCong refl refl tm tm′ | evalCong refl refl ty ty′
... | refl | refl = Coherent.tm l q q p h t

realizesAt : ∀ {u s} {T : Dom s} {W′ v Γ a A} → (p : T ~ W′ ∈ ⟦Univ⟧ u) → v ~ v ∈ᵣ At.El u p →
  RealTm p Γ a A v → Realizer Γ a A v T
realizesAt {u} p h t = let q = ~-left (⟦Univ⟧ u) p
                           self = coherentₗ p q h
  in realizes q self (Coherent.tm u p q q self t)
