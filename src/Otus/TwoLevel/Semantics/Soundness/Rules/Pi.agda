{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Rules.Pi where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
import Otus.TwoLevel.Syntax.Typed.Properties.Reason as Reason
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.TwoLevel.Semantics.Completeness.Relation.Neutral
open import Otus.TwoLevel.Semantics.Completeness.Relation.Interpretation
open import Otus.Semantics.Completeness.Relation.Evaluation
import Otus.TwoLevel.Semantics.Completeness.Fundamental as Model
open import Otus.TwoLevel.Semantics.Completeness.Validity using (asTypes; atType)
import Otus.TwoLevel.Syntax.Typed.Presupposition.Fund as P
open import Otus.TwoLevel.Semantics.Soundness.Weakening
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Stability
open import Otus.TwoLevel.Semantics.Soundness.Reflection
open import Otus.TwoLevel.Semantics.Soundness.Environment
open import Otus.TwoLevel.Semantics.Soundness.Rules.Subst
open import Otus.TwoLevel.Semantics.Soundness.Rules.Universe

open Related
open Product
open GluedTy
open GluedTm
open Realizer
open PropositionalEq
import Otus.TwoLevel.Semantics.Completeness.Rules.Pi as Model
open Layer using (PERUnivPi)

private
  variable
    π : Arrow _ _
    Γ Δ : Context
    σ : Substitution
    A B a b f : Tm _
    T W′ v w : Dom _
    ρ : Env
    u u₁ u₂ : Universe

liftEnv : (env : GluedEnv Δ Γ σ ρ) → Γ ⊢ A → (t : TypeInstance Δ σ ρ A) →
  GluedEnv (Δ ◁ (A [ σ ]ₑ)) (Γ ◁ A) (liftAt A σ) (ρ ++ (↑ NVar (ctxLength Δ) ∷ TypeInstance.tyValue t))
liftEnv {Δ} env A (instanceTy {level = u} ty p t) = let
    s = envTyped env
    As = formed t
    r = wkExt (wkId (tyWfCtx As)) As
    n = varNe (ctxLength Δ)
    var = TmVarᶻ As
    g = reflect p n var (typeWeak p t r) (freshNeutral As)
    v = realizes p (Readback.reflectNe u p n) g
  in envExtend (envWeak env r) A ty (changeReal (tmEqRefl var) (tyEqSubstSubst A s (display As)) v)

module PiInstance {Γ Δ : Context} {σ : Substitution} {ρ : Env} {ι sort} {π : Arrow ι sort} {A : Entry ι} {B : Tm sort} {T : Bound ι} {u : Universe}
  (env : GluedEnv Δ Γ σ ρ) (Aty : Γ ⊢ A) (Bty : Γ ◁ A ⊢ B) (va : ValidType Γ A) (vb : ValidType (Γ ◁ A) B)
  (runA : ⟦ A ⟧ ρ ⇝ T) (dom : T ~ T ∈ ⟦Univ⟧ u)
  (cod : ∀ {v w} → v ~ w ∈ᵣ At.El u dom →
    Related (⟦ ⟨ B ⟩ ρ ⟧⇐ [ v ]ₐ ⇝_) (⟦ ⟨ B ⟩ ρ ⟧⇐ [ w ]ₐ ⇝_) (PERUniv u)) where

  private
    p = PERUnivPi {π = π} dom cod
    s = envTyped env
    pi = tyPi {π = π} Aty Bty

  view : Observations.typeShape (gluing p) Δ (Pi π A B [ σ ]ₑ)
  view r = let
      g = wkSub r
      tail = envWeak env r
      sg = envTyped tail
      eq = tyEqTrans (tyEqSubstSubst pi s g) (tyEqPiSubst pi sg)
    in _ , _ , eq , instanceTypeAt (va tail) runA dom , λ t h a → let
        d = wkSub t
        arg = changeReal (tmEqRefl (typed a)) (tyEqSubstSubst Aty sg d) (realizes dom h a)
        e = envExtend (envWeak tail t) Aty runA arg
        fibers = cod h
        X = instanceTypeAt (vb e) (closure₁Inversion (runₗ fibers)) (result fibers)
      in typeChange (result fibers) (tyEqSym (familySubst sg Aty Bty d (typed a))) X

  type : RealTy p Δ (Pi π A B [ σ ]ₑ)
  type = glueTy (tySubst pi s) read view
    where
      read : TypeAt Δ (Pi π A B [ σ ]ₑ) (VPi π T (⟨ B ⟩ ρ))
      read {Ξ} r = let
          D , C , eq , d , family = view r
          Dty = formed d
          Cty = proj₂ (piTyInversion (proj₂ (tyEqWf eq)))
          t = wkExt (wkId (tyWfCtx Dty)) Dty
          var = TmVarᶻ Dty
          n = varNe (ctxLength Ξ)
          arg = reflect dom n var (typeWeak dom d t) (freshNeutral Dty)
          h = Readback.reflectNe u dom n
          fibers = cod h
          C′ = family t h arg
          ext = SbEqExtVar var
          conv = tyEqTrans (tyEqSubst₂ Cty (proj₁ (sbEqWf ext)) ext) (tyEqSubstId Cty)
          c = typeChange (result fibers) conv C′
          N , rb , _ = quoteType d (wkId (tyWfCtx Dty))
          M , rb′ , _ = quoteType c (wkId (tyWfCtx Cty))
          norm = tyEqPi Dty (readTyAt Dty (quoteType d) rb) (readTyAt Cty (quoteType c) rb′)
        in Pi π N M , RbPi rb (runₗ fibers) rb′ , tyEqTrans eq norm

piTerm : Γ ⊢ A ∷ Univ u₁ → Γ ◁ A ⊢ B ∷ Univ u₂ → ValidTerm Γ A (Univ u₁) → ValidTerm (Γ ◁ A) B (Univ u₂) →
  ValidTerm Γ (Pi π A B) (Univ (u₁ ⊔ᵤ u₂))
piTerm {Γ = Γ} {A = A} {u₁ = u₁} {B = B} {u₂ = u₂} {π = π} Γ⊢A∈u₁ Γ◁A⊢B∈u₂ Γ⊨A∈u₁ Γ◁A⊨B∈u₂ {Δ} {σ} {ρ} env
  with asTypes (proj₂ (Model.validTerm (P.tmFund (TmPi {π = π} Γ⊢A∈u₁ Γ◁A⊢B∈u₂))) (envMember env))
...| related (ETmPi ⟦A⟧⇝T _) (ETmPi ⟦A⟧⇝U _) H with Model.viewPi H
... | Model.piCode dom cod with evalCong refl refl ⟦A⟧⇝T ⟦A⟧⇝U
...  | refl = let
    u = u₁ ⊔ᵤ u₂
    Γ⊢A = tyRussel Γ⊢A∈u₁
    Γ◁A⊢B = tyRussel Γ◁A⊢B∈u₂
    Γ⊢PiAB∈u = TmPi {π = π} Γ⊢A∈u₁ Γ◁A⊢B∈u₂
    Δ⊢σ⇒Γ = envTyped env
    module I = PiInstance {π = π} env Γ⊢A Γ◁A⊢B (decode Γ⊨A∈u₁) (decode Γ◁A⊨B∈u₂) ⟦A⟧⇝T dom cod

    norm : NormalAt Δ (Pi π A B [ σ ]ₑ) (Univ u [ σ ]ₑ) (↓ VPi π _ (⟨ B ⟩ ρ) ∷ VUniv u)
    norm = λ {Ξ} {k} wk → let
        open Reason.TmEqReason
        δ = σ ∘ drop k
        Ξ⊢dropK⇒Δ = wkSub wk
        envδ = envWeak env wk
        Ξ⊢δ⇒Γ = envTyped envδ
        domδ = instanceTy ⟦A⟧⇝T dom (instanceTypeAt (decode Γ⊨A∈u₁ envδ) ⟦A⟧⇝T dom)
        N , ⌈T⌉≡N , Ξ⊢Aδ≡N = readUniverse envδ (Γ⊨A∈u₁ envδ) ⟦A⟧⇝T
        env↑δ = liftEnv envδ Γ⊢A domδ
        var~var = varNe (ctxLength Ξ)
        fibers = cod (Readback.reflectNe u dom var~var)
        ⟦B⟧⇝V = closure₁Inversion (runₗ fibers)
        M , ⌈V⌉≡M , Ξ◁Aδ⊢B↑δ≡M = readUniverse env↑δ (Γ◁A⊨B∈u₂ env↑δ) ⟦B⟧⇝V
        Ξ⊢Pi≡PiNM = Ξ ⊢begin-tm
            Pi π A B [ σ ]ₑ [ drop k ]ₑ
          tm-≡⟨ TmEqConv (TmEqSubstSubst Γ⊢PiAB∈u Δ⊢σ⇒Γ Ξ⊢dropK⇒Δ) (tyEqUSubst Ξ⊢δ⇒Γ) ⟩
            Pi π A B [ δ ]ₑ
          tm-≡⟨ TmEqPiSubst Γ⊢PiAB∈u Ξ⊢δ⇒Γ ⟩
            Pi π (A [ δ ]ₑ) (B [ liftAt A δ ]ₑ)
          tm-≡⟨ TmEqPi Ξ⊢Aδ≡N Ξ◁Aδ⊢B↑δ≡M ⟩∣
            Pi π N M ∎∷ Univ u
        Ξ⊢Uσ[dropK]≡U = tyEqTrans (tyEqSubst₁ (tyEqUSubst Δ⊢σ⇒Γ) Ξ⊢dropK⇒Δ) (tyEqUSubst Ξ⊢dropK⇒Δ)
      in Pi π N M , RbTy (RbPi ⌈T⌉≡N (runₗ fibers) ⌈V⌉≡M) , tmEqConv' Ξ⊢Pi≡PiNM Ξ⊢Uσ[dropK]≡U
  in instanceTm ETmUniv (ETmPi ⟦A⟧⇝T _)
       (inUniverse (PERUnivPi dom cod) I.type (TmSubst Γ⊢PiAB∈u Δ⊢σ⇒Γ) (tyEqUSubst Δ⊢σ⇒Γ) norm)

lamTerm : Γ ⊢ A → Γ ◁ A ⊢ b ∷ B → ValidType Γ A → ValidTerm (Γ ◁ A) b B → ValidTerm Γ (Lam π b) (Pi π A B)
lamTerm {Γ = Γ} {A = A} {b = b} {B = B} {π = π} Aty body va vb {Δ} {σ} {ρ} env
  with proj₂ (Model.validTerm (P.tmFund (TmLam {π = π} body))) (envMember env)
... | atType (related (ETmPi l _) (ETmPi r _) p) (related ETmLam ETmLam h) with Model.viewPi p
... | Model.piCode dom cod
  with evalCong refl refl l r
... | refl = let
    Bty = tmWfTy body
    Pty = tyPi {π = π} Aty Bty
    module I = PiInstance {π = π} env Aty Bty va (typeOf vb) l dom cod
    s = envTyped env
    lam = TmLam {π = π} body
    t = TmSubst lam s
    -- Write δ = σ ∘ drop k for the weakened substitution witnessed by sg,
    -- and a for the argument realized by w′. There are two ways to reach
    -- the body in the extended environment.
    --
    --   b [ liftAt A δ ]ₑ [ idₛ ◀ a ]ₑ     after β
    --     ≡ⱼ⟨ sub ⟩
    --   b [ δ ◀ a ]ₑ                   from bodyInst
    --
    -- instantiateFamily aligns the two types in the same way. The realizer
    -- raw starts at the bottom, so termChange uses contract backwards.
    action : Observations.termShape (gluing p) Δ (Lam π b [ σ ]ₑ) (Pi π A B [ σ ]ₑ) (VLam π (⟨ b ⟩ ρ))
    action = λ wk arg _ fn w X _ → let
        g = wkSub wk
        tail = envWeak env wk
        sg = envTyped tail
        d = instanceTypeAt (va tail) l dom
        argTy = sameType (formed (gluedType w)) (formed d) (quoteType (gluedType w)) (quoteType d)
        w′ = termChange dom (tmEqRefl (typed w)) argTy w
        ext = envExtend tail Aty l (realizes dom arg w′)
        fibers = cod arg
        bodyInst = vb ext
        instanceTm ty run real′ = bodyInst
        raw = instanceRealAt bodyInst run (closure₁Inversion (runₗ fibers)) (result fibers)
        eqType = sameType (formed (gluedType raw)) (formed X) (quoteType (gluedType raw)) (quoteType X)
        assoc = tyEqSubstSubst Pty s g
        view = tyEqPiSubst Pty sg
        eqFn = TmEqTrans (TmEqSym (TmEqConv fn assoc)) (TmEqTrans (TmEqSubstSubst lam s g) (TmEqLamSubst lam sg))
        argS = typed w′
        liftS = liftSb sg Aty
        sec = section (formed d) argS
        step = TmEqApp (proj₂ (tyEqWf view)) (TmEqConv eqFn view) (tmEqRefl argS)
        beta = TmEqPiBeta (formed d) (TmSubst body liftS) argS
        fiberEq = instantiateFamily sg Aty Bty argS
        sub = TmEqTrans (TmEqSubstSubst body liftS sec) (tmEqSubst₂ body (instantiateLift sg Aty argS))
        contract = TmEqTrans (TmEqConv (TmEqTrans step beta) fiberEq)
                             (TmEqConv sub (tyEqSubst₂ Bty (SbComp liftS sec) (instantiateLift sg Aty argS)))
      in _ , EAppBeta (EClosure₁ run) , termChange (result fibers) (TmEqSym contract) eqType raw
    norm = FunctionReadback.normal {π = π} dom cod (reflect dom) t I.type action
  in instanceTm (ETmPi l _) ETmLam (realizes p h (glueTm t I.type norm action))

-- The codomain B appears in three forms. Write s(t) for idₛ ◀ t.
--
--   B [ liftAt A σ ]ₑ [ s(a [ σ ]ₑ) ]ₑ    type of (f [ σ ]ₑ) ∙[ π ] (a [ σ ]ₑ)
--     ≡ⱼ⟨ appFiberEq ⟩
--   B [ s(a) ]ₑ [ σ ]ₑ                type of (f ∙[ π ] a) [ σ ]ₑ
--     ≡ⱼ⟨ sectionSubst ⟩
--   B [ σ ◀ a [ σ ]ₑ ]ₑ               type from envExtend
--
-- Start with X from the extended environment. Use sectionSubst backwards
-- to obtain X′ at the middle type. The function's termData then uses
-- appFiberEq to accept that type as the result of application.
appTerm : Γ ⊢ f ∷ Pi π A B → Γ ⊢ a ∷ A → ValidType (Γ ◁ A) B →
  ValidTerm Γ f (Pi π A B) → ValidTerm Γ a A → ValidTerm Γ (f ∙[ π ] a) (B [ idₛ ◀ a ]ₑ)
appTerm f a vb vf va env with vf env | va env
... | instanceTm (ETmPi l _) fn (realizes p h ft) | instanceTm ty arg v with Model.viewPi p
... | Model.piCode dom cod with evalCong refl refl ty l
... | refl = let
    s = envTyped env
    pi = tmWfTy f
    A , B = piTyInversion pi
    w = atCode dom v
    r = coherentₗ (code v) dom (member v)
    fibers = cod r
    tail = envExtend env A l v
    X = instanceTypeAt (vb tail) (closure₁Inversion (runₗ fibers)) (result fibers)
    eq = sectionSubst s A B a
    X′ = typeChange (result fibers) (tyEqSym eq) X
    As = tmWfTy (typed ft)
    view = tyEqTrans (tyEqSubstId As) (tyEqPiSubst pi s)
    id = wkId (sbWfCtx s)
    fnEq = tmEqConv' (TmEqSubstId (typed ft)) (tyEqSubstId As)
    coe = appFiberEq s A B a
    y , ap , b = termData ft id r view fnEq w X′ coe
    vp = h r
    align : ∀ {u s} {T : Dom s} {W′ x y z} {p : T ~ W′ ∈ ⟦Univ⟧ u} → x ≡ z → y ≡ z → x ~ y ∈ᵣ At.El u p →
      z ~ z ∈ᵣ At.El u p
    align = λ { refl refl r → r }
    yy = align {p = result fibers} (appCong refl refl (runₗ vp) ap) (appCong refl refl (runᵣ vp) ap) (result vp)
    real′ = realizesAt (result fibers) yy b
    appEq = TmEqAppSubst (TmApp f a) s
  in instanceTm (ETmSubst (ESbExt ESbId arg) (closure₁Inversion (runₗ fibers))) (ETmApp fn arg ap)
       (changeReal (TmEqSym appEq) (tyEqRefl (tmEqWfTy appEq)) real′)
