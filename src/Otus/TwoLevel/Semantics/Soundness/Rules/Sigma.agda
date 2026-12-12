{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Rules.Sigma where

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

open import Otus.TwoLevel.Semantics.Soundness.Rules.Pi using (liftEnv)

open Related
open Product
open GluedTy
open GluedTm
open Realizer
open PropositionalEq
open Layer using (PERUnivId; PERUnivLift; PERUnivSig₀; PERUnivSig₁; PERUnivSigma)
open Unit

private
  variable
    ι : Stage
    Γ Δ : Context
    σ : Substitution
    A B a b f : Tm _
    T W′ v w : Dom _
    ρ : Env
    u u₁ u₂ : Universe

sig₀Type : Γ ⊢ A ≡ⱼ Sig₀ → RealTy (Layer.PERUnivSig₀ {i = 0}) Γ A
sig₀Type eq = glueTy (proj₁ (tyEqWf eq)) (λ r → Sig₀ , RbSig₀ , tyEqTrans (tyEqSubst₁ eq (wkSub r)) (tyEqSig₀Subst (wkSub r))) tt

sig₀Term : ValidTerm Γ (Sig₀ {ι}) (Univ univ₀)
sig₀Term env = let
    s = envTyped env
    eq = TmEqSig₀Subst s
    ty = TmSubst (TmSig₀ (sbWfCodomain s)) s
    base : NormalAt _ Sig₀ (Univ univ₀) (↓ VSig₀ ∷ VUniv univ₀)
    base = λ r → Sig₀ , RbTy RbSig₀ , tmEqConv' (TmEqSig₀Subst (wkSub r)) (tyEqUSubst (wkSub r))
    norm = normalEq (TmEqSym eq) (tyEqSym (tyEqUSubst s)) base
  in instanceTm ETmUniv ETmSig₀ (inUniverse Layer.PERUnivSig₀ (sig₀Type (tyEqSig₀Subst s)) ty (tyEqUSubst s) norm)

tuple₀Term : ValidTerm Γ (Tuple₀ {ι}) Sig₀
tuple₀Term env = let
    s = envTyped env
    ty = TmSubst (TmTuple₀ (sbWfCodomain s)) s
    base : NormalAt _ Tuple₀ Sig₀ (↓ VTuple₀ ∷ VSig₀)
    base = λ r → Tuple₀ , RbTuple₀ , tmEqConv' (TmEqTuple₀Subst (wkSub r)) (tyEqSig₀Subst (wkSub r))
    eq = tyEqSig₀Subst s
    norm = normalEq (TmEqSym (TmEqTuple₀Subst s)) (tyEqSym eq) base
    real = glueTm ty (sig₀Type eq) norm tt
  in instanceTm ETmSig₀ ETmTuple₀ (realizes (PERUnivSig₀ {i = 0}) PERNil real)

private
  singleType : ∀ {u} (dom : T ~ T ∈ ⟦Univ⟧ u) → Γ ⊢ A → RealTy dom Γ A →
    RealTy (PERUnivSig₁ dom) Γ (Sig₁ A)
  singleType dom A d = glueTy (tySig₁ A)
    (λ r → let N , rb , tyEqJdg _ eq = quoteType d r
            in Sig₁ N , RbSig₁ rb , tyEqTrans (tyEqSig₁Subst A (wkSub r)) (tyEqRussel (TmEqSig₁ eq)))
    (λ r → _ , tyEqSig₁Subst A (wkSub r) , typeWeak dom d r)

  singleUniverse : Γ ⊢ A ∈ᵤ u → NormalAt Γ A (Univ u) (↓ T ∷ VUniv u) →
    NormalAt Γ (Sig₁ A) (Univ u) (↓ VSig₁ T ∷ VUniv u)
  singleUniverse A norm r with norm r
  ... | N , RbTy rb , eq = let
      conv = tyEqUSubst (wkSub r)
      step = TmEqTrans (TmEqSig₁Subst A (wkSub r)) (TmEqSig₁ (TmEqConv eq conv))
    in Sig₁ N , RbTy (RbSig₁ rb) , tmEqConv' step conv

sig₁Term : Γ ⊢ A ∈ᵤ u → ValidTerm Γ A (Univ u) → ValidTerm Γ (Sig₁ A) (Univ u)
sig₁Term A va env with va env
... | instanceTm ETmUniv run (realizes p _ d) = let
    s = envTyped env
    conv = tyEqUSubst s
    dom , D = universeData p d
    code = PERUnivSig₁ dom
    eq = TmEqSig₁Subst A s
    ty = typeChange code (tyEqSym (tyEqRussel eq)) (singleType dom (formed D) D)
    norm = singleUniverse (TmTyConv (typed d) conv) (normalEq (tmEqRefl (typed d)) conv (termReadback d))
  in instanceTm ETmUniv (ETmSig₁ run)
       (inUniverse code ty (TmSubst (TmSig₁ A) s) conv (normalEq (TmEqSym eq) (tyEqSym conv) norm))

private
  singleIntro : ∀ {u} (dom : T ~ T ∈ ⟦Univ⟧ u) → RealTm dom Γ a A v →
    RealTm (PERUnivSig₁ dom) Γ (Tuple₁ a) (Sig₁ A) (VTuple₁ v)
  singleIntro {T = T} {Γ = Γ} {a = a} {A = A} {v = v} dom d = let
      ty = typed d
      D = formed (gluedType d)
      one = TmTuple₁ ty
      act : Observations.termShape (gluing (PERUnivSig₁ dom)) Γ (Tuple₁ a) (Sig₁ A) (VTuple₁ v)
      act = λ r eq → let
          g = wkSub r
          view = tyEqSig₁Subst D g
          step = TmEqConv (TmEqTrans (TmEqSym eq) (TmEqTuple₁Subst ty g)) view
          beta = TmEqTrans (TmEqFst₁ (tySubst D g) step) (TmEqFst₁Beta (TmSubst ty g))
          field′ = termChange dom (TmEqSym beta) (tyEqRefl (tySubst D g)) (termWeak dom d r)
        in _ , _ , view , ESingle , field′
    in glueTm one (singleType dom D (gluedType d)) (singleNormal dom one act) act

tuple₁Term : Γ ⊢ a ∷ A → ValidTerm Γ a A → ValidTerm Γ (Tuple₁ a) (Sig₁ A)
tuple₁Term a va env with va env
... | instanceTm T x (realizes dom h d) = let
    s = envTyped env
    v = realizes (PERUnivSig₁ dom) (_ , _ , ESingle , ESingle , h) (singleIntro dom d)
    eq = tyEqSig₁Subst (tmWfTy a) s
    change = TmEqSym (TmEqConv (TmEqTuple₁Subst a s) eq)
  in instanceTm (ETmSig₁ T) (ETmTuple₁ x) (changeReal change (tyEqSym eq) v)

module SigmaInstance {Γ Δ : Context} {σ : Substitution} {ρ : Env} {ι} {A B : Entry ι} {T : Bound ι} {u : Universe}
  (env : GluedEnv Δ Γ σ ρ) (Aty : Γ ⊢ A) (Bty : Γ ◁ A ⊢ B) (va : ValidType Γ A) (vb : ValidType (Γ ◁ A) B)
  (runA : ⟦ A ⟧ ρ ⇝ T) (dom : T ~ T ∈ ⟦Univ⟧ u)
  (cod : ∀ {v w} → v ~ w ∈ᵣ At.El u dom →
    Related (⟦ ⟨ B ⟩ ρ ⟧⇐ [ v ]ₐ ⇝_) (⟦ ⟨ B ⟩ ρ ⟧⇐ [ w ]ₐ ⇝_) (PERUniv u)) where

  private
    p = PERUnivSigma dom cod
    s = envTyped env
    pairTy = tySigma Aty Bty

  view : Observations.typeShape (gluing p) Δ (Sigma A B [ σ ]ₑ)
  view r = let
      g = wkSub r
      tail = envWeak env r
      sg = envTyped tail
      eq = tyEqTrans (tyEqSubstSubst pairTy s g) (tyEqSigmaSubst Aty Bty sg)
    in _ , _ , eq , instanceTypeAt (va tail) runA dom , λ t h a → let
        d = wkSub t
        arg = changeReal (tmEqRefl (typed a)) (tyEqSubstSubst Aty sg d) (realizes dom h a)
        e = envExtend (envWeak tail t) Aty runA arg
        fibers = cod h
        X = instanceTypeAt (vb e) (closure₁Inversion (runₗ fibers)) (result fibers)
      in typeChange (result fibers) (tyEqSym (familySubst sg Aty Bty d (typed a))) X

  type : RealTy p Δ (Sigma A B [ σ ]ₑ)
  type = glueTy (tySubst pairTy s) read view
    where
      read : TypeAt Δ (Sigma A B [ σ ]ₑ) (VSigma T (⟨ B ⟩ ρ))
      read {Ξ} r = let
          D , C , eq , d , family = view r
          Dty = formed d
          Cty = proj₂ (sigmaTyInversion (proj₂ (tyEqWf eq)))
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
          norm = tyEqSigma Dty (readTyAt Dty (quoteType d) rb) (readTyAt Cty (quoteType c) rb′)
        in Sigma N M , RbSigma rb (runₗ fibers) rb′ , tyEqTrans eq norm

sigmaTerm : Γ ⊢ A ∷ Univ u₁ → Γ ◁ A ⊢ B ∷ Univ u₂ → ValidTerm Γ A (Univ u₁) → ValidTerm (Γ ◁ A) B (Univ u₂) →
  ValidTerm Γ (Sigma A B) (Univ (u₁ ⊔ᵤ u₂))
sigmaTerm {Γ = Γ} {A = A} {u₁ = u₁} {B = B} {u₂ = u₂} Γ⊢A∈u₁ Γ◁A⊢B∈u₂ Γ⊨A∈u₁ Γ◁A⊨B∈u₂ {Δ} {σ} {ρ} env
  with asTypes (proj₂ (Model.validTerm (P.tmFund (TmSigma Γ⊢A∈u₁ Γ◁A⊢B∈u₂))) (envMember env))
...| related (ETmSigma ⟦A⟧⇝T _) (ETmSigma ⟦A⟧⇝U _) (PERUnivSigma dom cod) with evalCong refl refl ⟦A⟧⇝T ⟦A⟧⇝U
...  | refl = let
    u = u₁ ⊔ᵤ u₂
    Γ⊢A = tyRussel Γ⊢A∈u₁
    Γ◁A⊢B = tyRussel Γ◁A⊢B∈u₂
    Γ⊢SigmaAB∈u = TmSigma Γ⊢A∈u₁ Γ◁A⊢B∈u₂
    Δ⊢σ⇒Γ = envTyped env
    module I = SigmaInstance env Γ⊢A Γ◁A⊢B (decode Γ⊨A∈u₁) (decode Γ◁A⊨B∈u₂) ⟦A⟧⇝T dom cod

    norm : NormalAt Δ (Sigma A B [ σ ]ₑ) (Univ u [ σ ]ₑ) (↓ VSigma _ (⟨ B ⟩ ρ) ∷ VUniv u)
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
        Ξ⊢Sigma≡SigmaNM = Ξ ⊢begin-tm
            Sigma A B [ σ ]ₑ [ drop k ]ₑ
          tm-≡⟨ TmEqConv (TmEqSubstSubst Γ⊢SigmaAB∈u Δ⊢σ⇒Γ Ξ⊢dropK⇒Δ) (tyEqUSubst Ξ⊢δ⇒Γ) ⟩
            Sigma A B [ δ ]ₑ
          tm-≡⟨ TmEqSigmaSubst Γ⊢A∈u₁ Γ◁A⊢B∈u₂ Ξ⊢δ⇒Γ ⟩
            Sigma (A [ δ ]ₑ) (B [ liftAt A δ ]ₑ)
          tm-≡⟨ TmEqSigma (tySubst Γ⊢A Ξ⊢δ⇒Γ) Ξ⊢Aδ≡N Ξ◁Aδ⊢B↑δ≡M ⟩∣
            Sigma N M ∎∷ Univ u
        Ξ⊢Uσ[dropK]≡U = tyEqTrans (tyEqSubst₁ (tyEqUSubst Δ⊢σ⇒Γ) Ξ⊢dropK⇒Δ) (tyEqUSubst Ξ⊢dropK⇒Δ)
      in Sigma N M , RbTy (RbSigma ⌈T⌉≡N (runₗ fibers) ⌈V⌉≡M) , tmEqConv' Ξ⊢Sigma≡SigmaNM Ξ⊢Uσ[dropK]≡U
  in instanceTm ETmUniv (ETmSigma ⟦A⟧⇝T _)
       (inUniverse (PERUnivSigma dom cod) I.type (TmSubst Γ⊢SigmaAB∈u Δ⊢σ⇒Γ) (tyEqUSubst Δ⊢σ⇒Γ) norm)

-- In the second projection the type changes twice, once when the
-- representative is changed to a pair and once by the first β rule.
private
  componentEq : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ a ∷ A → Γ ⊢ b ∷ B [ idₛ ◀ a ]ₑ →
    Γ ⊢ f ≡ⱼ Pair a b ∷ Sigma A B →
    (Γ ⊢ a ≡ⱼ Fst f ∷ A) × (Γ ⊢ b ≡ⱼ Snd f ∷ B [ idₛ ◀ a ]ₑ)
  componentEq A B a b eq = let
      pair = TmPair A B a b
      first = TmEqTrans (TmEqSym (TmEqFstBeta A B a b)) (TmEqFst A B (TmEqSym eq))
      snd = TmEqSnd A B (TmEqSym eq)
      conv = fiberEq A B (TmFst A B pair) (TmEqFstBeta A B a b)
    in first , TmEqTrans (TmEqSym (TmEqSndBeta A B a b)) (TmEqConv snd conv)

pairTerm : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ a ∷ A → Γ ⊢ b ∷ B [ idₛ ◀ a ]ₑ →
  ValidType Γ A → ValidType (Γ ◁ A) B → ValidTerm Γ a A → ValidTerm Γ b (B [ idₛ ◀ a ]ₑ) →
  ValidTerm Γ (Pair a b) (Sigma A B)
pairTerm {Γ = Γ} {A = A} {B = B} {a = a} {b = b} D C x y vd vc vx vy {Δ} {σ} env
  with proj₂ (Model.validTerm (P.tmFund (TmPair D C x y))) (envMember env)
... | atType (related (ETmSigma T _) (ETmSigma W′ _) p@(PERUnivSigma dom cod))
             (related (ETmPair X Y) (ETmPair X′ Y′) (_ , _ , _ , _ , EPair , EPair , h , k))
  with evalCong refl refl T W′ | evalCong refl refl X X′ | evalCong refl refl Y Y′
... | refl | refl | refl = let
    module I = SigmaInstance env D C vd vc T dom cod
    s = envTyped env
    pair = TmPair D C x y
    t = TmSubst pair s
    act : Observations.termShape (gluing p) Δ (Pair a b [ σ ]ₑ) (Sigma A B [ σ ]ₑ) (VPair _ _)
    act = λ r eq → let
        w = wkSub r
        tail = envWeak env r
        g = envTyped tail
        D′ = tySubst D g
        C′ = tySubst C (liftSb g D)
        conv = tyEqSubstSubst (tySigma D C) s w
        view = tyEqSigmaSubst D C g
        push = TmEqTrans (TmEqSubstSubst pair s w) (TmEqPairSubst D C x y g)
        change = TmEqConv (TmEqTrans (TmEqConv (TmEqSym eq) conv) push) view
        dx = instanceRealAt (vx tail) X T dom
        F = cod h
        Yty = ETmSubst (ESbExt ESbId X) (closure₁Inversion (runₗ F))
        cy = instanceRealAt (vy tail) Y Yty (result F)
        align = fiberSubst g D C x
        first , second = componentEq D′ C′ (typed dx) (tmTyConv' (typed cy) align) change
        head = termChange dom first (tyEqRefl D′) dx
        fiber = fiberEq D′ C′ (typed dx) first
        rest = termChange (result F) (TmEqConv second align) (tyEqTrans (tyEqSym align) fiber) cy
      in _ , _ , _ , _ , tyEqTrans conv view , EPair , h , head , rest
    norm = pairNormal dom cod t act
    m = _ , _ , _ , _ , EPair , EPair , h , k
  in instanceTm (ETmSigma T _) (ETmPair X Y) (realizes p m (glueTm t I.type norm act))

private
  representative : Γ ⊢ a ∷ A → Γ ⊢ a [ idₛ ]ₑ ≡ⱼ a ∷ A [ idₛ ]ₑ
  representative a = tmEqConv' (TmEqSubstId a) (tyEqSubstId (tmWfTy a))

  -- The view obtained from the scrutinee and the type supplied by the
  -- rule may differ syntactically. Their readbacks at T agree.
  project : ∀ {u W′} {d : T ~ W′ ∈ ⟦Univ⟧ u} → RealTm d Γ a A v → RealTy d Γ B →
    v ~ v ∈ ⟦El⟧ d → Γ ⊢ b ≡ⱼ a ∷ B → Realizer Γ b B v T
  project {d = d} a B h eq = let
      A = gluedType a
      conv = sameType (formed A) (formed B) (quoteType A) (quoteType B)
    in realizesAt d h (termChange d (tmEqConv' (TmEqSym eq) conv) conv a)

fst₁Term : Γ ⊢ A → Γ ⊢ f ∷ Sig₁ A → ValidType Γ A → ValidTerm Γ f (Sig₁ A) →
  ValidTerm Γ (Fst f) A
fst₁Term A f va vf env with vf env
... | instanceTm (ETmSig₁ T) run (realizes (PERUnivSig₁ dom) (_ , _ , l , _ , h) p) = let
    s = envTyped env
    _ , _ , _ , split , d = termData p (wkId (sbWfCtx s)) (representative (typed p))
    mem = ~-left (⟦El⟧ dom) (~-convₗ (⟦El⟧ dom) (proj₁ (splitCong refl split l)) h)
    value = project {d = dom} d (instanceTypeAt (va env) T dom) mem (TmEqFst₁Subst A f s)
  in instanceTm T (ETmFst run split) value

fstTerm : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ f ∷ Sigma A B → ValidType Γ A → ValidTerm Γ f (Sigma A B) →
  ValidTerm Γ (Fst f) A
fstTerm A B f va vf env with vf env
... | instanceTm (ETmSigma T _) run (realizes (PERUnivSigma dom cod) _ p) = let
    s = envTyped env
    _ , _ , _ , _ , _ , split , h , d , _ = termData p (wkId (sbWfCtx s)) (representative (typed p))
    value = project {d = dom} d (instanceTypeAt (va env) T dom) h (TmEqFstSubst A B f s)
  in instanceTm T (ETmFst run split) value

sndTerm : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ f ∷ Sigma A B →
  ValidType Γ A → ValidType (Γ ◁ A) B → ValidTerm Γ f (Sigma A B) →
  ValidTerm Γ (Snd f) (B [ idₛ ◀ Fst f ]ₑ)
sndTerm A B f va vb vf env with vf env
... | instanceTm (ETmSigma T _) run (realizes (PERUnivSigma dom cod) (_ , _ , _ , _ , l , _ , h , k) p) = let
    s = envTyped env
    _ , _ , _ , _ , _ , split , arg , d , c = termData p (wkId (sbWfCtx s)) (representative (typed p))
    first = project {d = dom} d (instanceTypeAt (va env) T dom) arg (TmEqFstSubst A B f s)
    ext = envExtend env A T first
    F = cod arg
    tailRun = closure₁Inversion (runₗ F)
    C = instanceTypeAt (vb ext) tailRun (result F)
    conv = sectionSubst s A B (TmFst A B f)
    target = typeChange (result F) (tyEqSym conv) C
    -- Both semantic views split the same value. Determinism identifies
    -- the head, hence the fiber at which to transport the tail.
    dx , dy = splitCong refl split l
    align = evalClosureCong refl (cong [_]ₐ (≡-sym dx)) (runₗ (cod h)) (runₗ F)
    tails = coherentₗ′ align (result (cod h)) (result F) k
    R = ⟦El⟧ (result F)
    mem = ~-left R (~-convₗ R dy tails)
    eq = TmEqSndSubst A B f s
    value = project {d = result F} c target mem eq
    evalTy = ETmSubst (ESbExt ESbId (ETmFst run split)) tailRun
  in instanceTm evalTy (ETmSnd run split) value
