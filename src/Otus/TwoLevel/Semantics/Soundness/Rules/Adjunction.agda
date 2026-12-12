{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Rules.Adjunction where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.TwoLevel.Semantics.Completeness.Relation.Neutral
open import Otus.TwoLevel.Semantics.Completeness.Relation.Interpretation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Completeness.Rules.Adjunction using (module Sequencing)
open import Otus.TwoLevel.Semantics.Soundness.Weakening
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Stability
open import Otus.TwoLevel.Semantics.Soundness.Reflection
open import Otus.TwoLevel.Semantics.Soundness.Environment
open import Otus.TwoLevel.Semantics.Soundness.Rules.Universe

open Related
open Product
open GluedTy
open GluedTm
open Realizer
open PropositionalEq
open Layer using (PERU; PERF; PERUnivPi)
open Unit

private
  variable
    Γ Δ : Context
    A B a b f : Tm _
    T v : Dom _
    u : Universe
    j : ℕ
    X t k : Comp

private
  suspensionType : ∀ {u} (dom : T ~ T ∈ ⟦Univ⟧ u) → Γ ⊢ A → RealTy dom Γ A →
    RealTy (PERU dom) Γ (U A)
  suspensionType dom A d = glueTy (tyU A)
    (λ r → let N , rb , tyEqJdg _ eq = quoteType d r
            in U N , RbU rb , tyEqTrans (tyEqUSuspend A (wkSub r)) (tyEqRussel (TmEqU eq)))
    (λ r → _ , tyEqUSuspend A (wkSub r) , typeWeak dom d r)

  suspensionUniverse : Γ ⊢ A ∈ᵤ u → NormalAt Γ A (Univ u) (↓ T ∷ VUniv u) →
    NormalAt Γ (U A) (Univ u) (↓ VU T ∷ VUniv u)
  suspensionUniverse A norm r with norm r
  ... | N , RbTy rb , eq = let
      conv = tyEqUSubst (wkSub r)
      step = TmEqTrans (TmEqThunkTySubst A (wkSub r)) (TmEqU (TmEqConv eq (tyEqUSubst (wkSub r))))
    in U N , RbTy (RbU rb) , tmEqConv' step conv

uTerm : Γ ⊢ A ∈ᵤ u → ValidTerm Γ A (Univ u) → ValidTerm Γ (U A) (Univ u)
uTerm A va env with va env
... | instanceTm ETmUniv run (realizes p _ d) = let
    s = envTyped env
    dom , D = universeData p d
    code = PERU dom
    eq = TmEqThunkTySubst A s
    ty = typeChange code (tyEqSym (tyEqRussel eq)) (suspensionType dom (formed D) D)
    norm = suspensionUniverse (TmTyConv (typed d) (tyEqUSubst s)) (normalEq (tmEqRefl (typed d)) (tyEqUSubst s) (termReadback d))
  in instanceTm ETmUniv (ETmU run)
       (inUniverse code ty (TmSubst (TmU A) s) (tyEqUSubst s) (normalEq (TmEqSym eq) (tyEqSym (tyEqUSubst s)) norm))

private
  suspensionIntro : ∀ {u} (dom : T ~ T ∈ ⟦Univ⟧ u) → RealTm dom Γ a A v →
    RealTm (PERU dom) Γ (Thunk a) (U A) (VThunk v)
  suspensionIntro {T} {Γ} {a} {A} {v} dom d = let
      ty = typed d
      D = formed (gluedType d)
      thunk = TmThunk ty
      act : Observations.termShape (gluing (PERU dom)) Γ (Thunk a) (U A) (VThunk v)
      act = λ r eq → let
          g = wkSub r
          view = tyEqUSuspend D g
          step = TmEqConv (TmEqTrans (TmEqSym eq) (TmEqThunkSubst ty g)) view
          beta = TmEqTrans (TmEqForce (tySubst D g) step) (TmEqForceBeta (TmSubst ty g))
          body = termChange dom (TmEqSym beta) (tyEqRefl (tySubst D g)) (termWeak dom d r)
        in _ , _ , view , EForce , body
    in glueTm thunk (suspensionType dom D (gluedType d)) (thunkNormal dom thunk act) act

thunkTerm : Γ ⊢ a ∷ A → ValidTerm Γ a A → ValidTerm Γ (Thunk a) (U A)
thunkTerm a va env with va env
... | instanceTm T x (realizes dom h d) = let
    s = envTyped env
    v = realizes (PERU dom) (related EForce EForce h) (suspensionIntro dom d)
    eq = tyEqUSuspend (tmWfTy a) s
    change = TmEqSym (TmEqConv (TmEqThunkSubst a s) eq)
  in instanceTm (ETmU T) (ETmThunk x) (changeReal change (tyEqSym eq) v)

private
  representative : ∀ {s} {a A : Tm s} → Γ ⊢ a ∷ A → Γ ⊢ a [ idₛ ]ₑ ≡ⱼ a ∷ A [ idₛ ]ₑ
  representative a = tmEqConv' (TmEqSubstId a) (tyEqSubstId (tmWfTy a))

  -- The view obtained from the scrutinee and the type supplied by the
  -- rule may differ syntactically. Their readbacks at T agree.
  realizeForce : ∀ {u W′} {a A b B : Comp} {d : T ~ W′ ∈ ⟦Univ⟧ u} → RealTm d Γ a A v → RealTy d Γ B →
    v ~ v ∈ ⟦El⟧ d → Γ ⊢ b ≡ⱼ a ∷ B → Realizer Γ b B v T
  realizeForce {d = d} a B h eq = let
      A = gluedType a
      conv = sameType (formed A) (formed B) (quoteType A) (quoteType B)
    in realizesAt d h (termChange d (tmEqConv' (TmEqSym eq) conv) conv a)

forceTerm : Γ ⊢ X → Γ ⊢ f ∷ U X → ValidType Γ X → ValidTerm Γ f (U X) →
  ValidTerm Γ (Force f) X
forceTerm A f va vf env with vf env
... | instanceTm (ETmU T) run (realizes (PERU dom) (related l _ h) p) = let
    s = envTyped env
    _ , _ , _ , forced , d = termData p (wkId (sbWfCtx s)) (representative (typed p))
    mem = ~-left (⟦El⟧ dom) (~-convₗ (⟦El⟧ dom) (forceCong refl forced l) h)
    value = realizeForce {d = dom} d (instanceTypeAt (va env) T dom) mem (TmEqForceSubst A f s)
  in instanceTm T (ETmForce run forced) value

private
  freeType : ∀ {u} (dom : T ~ T ∈ ⟦Univ⟧ u) → Γ ⊢ A → RealTy dom Γ A →
    RealTy (PERF {k = j} dom) Γ (Free j A)
  freeType {j = j} dom A d = glueTy (tyFree A)
    (λ r → let N , rb , tyEqJdg _ eq = quoteType d r
            in Free j N , RbFree rb , tyEqTrans (tyEqFreeSubst A (wkSub r)) (tyEqRussel (TmEqFree eq)))
    tt

  freeUniverse : Γ ⊢ A ∈ᵤ u → NormalAt Γ A (Univ u) (↓ T ∷ VUniv u) →
    NormalAt Γ (Free j A) (Univ u) (↓ VFree j T ∷ VUniv u)
  freeUniverse {j = j} A norm r with norm r
  ... | N , RbTy rb , eq = let
      conv = tyEqUSubst (wkSub r)
      step = TmEqTrans (TmEqFreeSubst A (wkSub r)) (TmEqFree (TmEqConv eq (tyEqUSubst (wkSub r))))
    in Free j N , RbTy (RbFree rb) , tmEqConv' step conv

freeTerm : Γ ⊢ A ∈ᵤ u → ValidTerm Γ A (Univ u) → ValidTerm Γ (Free j A) (Univ u)
freeTerm {j = j} A va env with va env
... | instanceTm ETmUniv run (realizes p _ d) = let
    s = envTyped env
    dom , D = universeData p d
    code = PERF {k = j} dom
    eq = TmEqFreeSubst A s
    ty = typeChange code (tyEqSym (tyEqRussel eq)) (freeType dom (formed D) D)
    norm = freeUniverse (TmTyConv (typed d) (tyEqUSubst s)) (normalEq (tmEqRefl (typed d)) (tyEqUSubst s) (termReadback d))
  in instanceTm ETmUniv (ETmFree run)
       (inUniverse code ty (TmSubst (TmFree A) s) (tyEqUSubst s) (normalEq (TmEqSym eq) (tyEqSym (tyEqUSubst s)) norm))

private
  retIntro : ∀ {u} (dom : T ~ T ∈ ⟦Univ⟧ u) → RealTm dom Γ a A v →
    RealTm (PERF dom) Γ (Ret j a) (Free j A) (VRet v)
  retIntro {T} {Γ} {a} {A} {v} {j = j} dom d = let
      ty = typed d
      D = formed (gluedType d)
      norm : NormalAt Γ (Ret j a) (Free j A) (↓ VRet v ∷ VFree j T)
      norm = λ r → let a , rb , eq = termReadback d r
                       prop = TmEqRetSubst ty (wkSub r)
                       cong′ = tmEqConv' (TmEqRet eq) (tyEqFreeSubst D (wkSub r))
                   in Ret j a , RbRet rb , TmEqTrans prop cong′
    in glueTm (TmRet ty) (freeType dom D (gluedType d)) norm λ r eq →
      yielded (TmEqConv (TmEqTrans (TmEqSym eq) (TmEqRetSubst ty (wkSub r)))
                        (tyEqFreeSubst D (wkSub r))) (termWeak dom d r)

retTerm : Γ ⊢ a ∷ A → ValidTerm Γ a A → ValidTerm Γ (Ret j a) (Free j A)
retTerm a va env with va env
... | instanceTm T x (realizes dom h d) = let
    s = envTyped env
    eq = tyEqFreeSubst (tmWfTy a) s
    change = TmEqSym (TmEqConv (TmEqRetSubst a s) eq)
    v = realizes (PERF dom) (returns h) (retIntro dom d)
  in instanceTm (ETmFree T) (ETmRet x) (changeReal change (tyEqSym eq) v)

private
  instantiate : ∀ {Γ σ ρ} {a A B : Comp} {T u} →
    TermInstance Γ σ ρ a A → ⟦ A ⟧ ρ ⇝ T → (p : T ~ T ∈ ⟦Univ⟧ u) → Γ ⊢ A [ σ ]ₑ ≡ⱼ B →
    Σ[ v ∈ Computation ] ⟦ a ⟧ ρ ⇝ v × v ~ v ∈ ⟦El⟧ p × RealTm p Γ (a [ σ ]ₑ) B v
  instantiate (instanceTm ty tm r) ty′ p eq with evalCong refl refl ty ty′
  ... | refl = _ , tm , coherentₗ (code r) p (member r) ,
                    termChange p (tmEqRefl (typed (glued r))) eq (atCode p r)

-- Work at the join of the levels of the payload and the result.
-- The continuation has a constant semantic codomain R, even after
-- switching to a different syntactic representative of its argument.
module Binding {Γ Δ σ ρ j A X t k T R u}
  (env : GluedEnv Δ Γ σ ρ)
  (Aty : Γ ⊢ A) (Xty : Γ ⊢ X) (prod : Γ ⊢ t ∷ Free j A) (cont : Γ ⊢ k ∷ Cont A X)
  (runA : ⟦ A ⟧ ρ ⇝ T) (runX : ⟦ X ⟧ ρ ⇝ R)
  (p : T ~ T ∈ ⟦Univ⟧ u) (q : R ~ R ∈ ⟦Univ⟧ u)
  (d : RealTy p Δ (A [ σ ]ₑ)) (z : RealTy q Δ (X [ σ ]ₑ)) where

  private
    module S = Sequencing {j = j} (related runA runA p) (related runX runX q)
    P = result S.producer
    K = result S.continuation
    s = envTyped env
    D = formed d
    Z = formed z
    prop = TmEqBindSubst Aty Xty prod cont s

    -- Invert readback of the continuation at its Pi computation type. The
    -- computation after the fresh argument is read at R, regardless
    -- of any future frames such as an application of the let itself.
    frame : ∀ {x B Y a b n w} → ⌈ T ⌉ᵗʸ x ≡ᵣ B → ⌈ R ⌉ᵗʸ x ≡ᵣ Y → ⌈ n ⌉ⁿ x ≡ᵣ a →
      ⌈ ↓ w ∷ left S.continuation ⌉ x ≡ᵣ b →
      ⌈ NLet j T R n w ⌉ⁿ x ≡ᵣ Bind j B Y a b
    frame l r e (RbLam app cod body)
      with evalClosureCong refl refl cod (EClosure₁ (ETmSubst (ESbDropₛ ESbId) runX))
    ... | refl = RbNLet l r e app body

    neutral : ∀ {n V w} → RealTm P Δ (t [ σ ]ₑ) (Free j (A [ σ ]ₑ)) (↑ n ∷ V) →
      RealTm K Δ (k [ σ ]ₑ) (Cont (A [ σ ]ₑ) (X [ σ ]ₑ)) w →
      NeutralAt Δ (Bind j (A [ σ ]ₑ) (X [ σ ]ₑ) (t [ σ ]ₑ) (k [ σ ]ₑ)) (X [ σ ]ₑ) (NLet j T R n w)
    neutral a b r with termReadback a r
    ... | t′ , RbNFree rt , et = let
        g = wkSub r
        A′ , ra , ea = quoteType d r
        X′ , rx , ex = quoteType z r
        k′ , rk , ek = termReadback b r
        subst′ = TmEqBindSubst D Z (typed a) (typed b) g
        eq = TmEqBind ea ex (TmEqConv et (tyEqFreeSubst D g)) (TmEqConv ek (tyEqContSubst D Z g))
      in Bind j A′ X′ t′ k′ , frame ra rx rt rk , TmEqTrans subst′ eq

    run : ∀ {v w} → ⟦ t ⟧ ρ ⇝ v → v ~ v ∈ ⟦El⟧ P → RealTm P Δ (t [ σ ]ₑ) (Free j (A [ σ ]ₑ)) v →
      ⟦ k ⟧ ρ ⇝ w → w ~ w ∈ ⟦El⟧ K → RealTm K Δ (k [ σ ]ₑ) (Cont (A [ σ ]ₑ) (X [ σ ]ₑ)) w →
      TermInstance Δ σ ρ (Bind j A X t k) X
    run f (blocked ne) a g h b = let
        spine = λ x → let
            A′ , la , ra = Readback.readType u p x
            X′ , lx , rx = Readback.readType u q x
            t′ , lt , rt = ne x
            k′ , lk , rk = Readback.readTerm u K h x
          in Bind j A′ X′ t′ k′ , frame la lx lt lk , frame ra rx rt rk
        wf = TmBind D Z (typed a) (typed b)
        real = realizes q (Readback.reflectNe u q spine) (reflect q spine wf z (neutral a b))
      in instanceTm runX (ETmBindN f runA runX g) (changeReal (TmEqSym prop) (tyEqRefl Z) real)
    run f (returns arg) a g h b with termData a (wkId (sbWfCtx s)) (representative (typed a))
    ... | yielded eq r = let
        D′ = gluedType r
        conv = sameType (formed D′) D (quoteType D′) (quoteType d)
        r′ = termChange p (tmEqRefl (typed r)) conv r
        k′ = typed b
        step = TmEqBind (tyEqRefl D) (tyEqRefl Z) (TmEqConv eq (tyEqFree conv)) (tmEqRefl k′)
        beta = TmEqTrans prop (TmEqTrans step (TmEqBindBeta D Z (typed r′) k′))
        y , ap , res = termData b (wkId (sbWfCtx s)) arg (tyEqSubstId (tyCont D Z))
                         (representative k′) r′ z (forgetArg D Z (typed r′))
        acts = h arg
        mem = ~-left (⟦El⟧ q) (~-convₗ (⟦El⟧ q) (appCong refl refl ap (runₗ acts)) (result acts))
      in instanceTm runX (ETmBindRet f g ap) (realizes q mem (termChange q (TmEqSym beta) (tyEqRefl Z) res))

  bind : TermInstance Δ σ ρ t (Free j A) → TermInstance Δ σ ρ k (Cont A X) →
    TermInstance Δ σ ρ (Bind j A X t k) X
  bind a b = let
      _ , f , e , t′ = instantiate a (runₗ S.producer) P (tyEqFreeSubst Aty s)
      _ , g , h , k′ = instantiate b (runₗ S.continuation) K (tyEqContSubst Aty Xty s)
    in run f e t′ g h k′

bindTerm : Γ ⊢ A → Γ ⊢ X → Γ ⊢ t ∷ Free j A → Γ ⊢ k ∷ Cont A X →
  ValidType Γ A → ValidType Γ X → ValidTerm Γ t (Free j A) → ValidTerm Γ k (Cont A X) →
  ValidTerm Γ (Bind j A X t k) X
bindTerm A X t k va vx vt vk env = let
    a = va env
    x = vx env
    instanceTy {level = u} runA p _ = a
    instanceTy {level = v} runX q _ = x
    P = raiseTypes (u₁⊆u₁⊔u₂ {u₂ = v}) p
    Q = raiseTypes (u₂⊆u₁⊔u₂ {u₁ = u}) q
    module B = Binding env A X t k runA runX P Q (instanceTypeAt a runA P) (instanceTypeAt x runX Q)
  in B.bind (vt env) (vk env)
