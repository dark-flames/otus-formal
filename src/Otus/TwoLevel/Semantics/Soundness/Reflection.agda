{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Reflection where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.TwoLevel.Semantics.Completeness.Relation.Neutral
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.TwoLevel.Semantics.Completeness.Relation.Interpretation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Soundness.Nat
open import Otus.TwoLevel.Semantics.Soundness.Weakening
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Stability

open Product
open PropositionalEq
open Related
open GluedTy
open GluedTm
open Layer using (PERUnivNat; PERUnivId; PERUnivLift; PERUnivSig₀; PERUnivSig₁; PERUnivSigma; PERU; PERF; PERUnivPi; PERUnivNe; PERUnivUniv)
open Unit

private
  variable
    π : Arrow _ _
    Γ Δ : Context
    A B C D a f : Tm _
    u : Universe
    T W′ v w : Dom _
    E F : Closure _
    e : Neutral _
    γ : Substitution

appFiberEq : Γ ⊢ γ ⇒ Δ → Δ ⊢ D → Δ ◁ D ⊢ C → Δ ⊢ a ∷ D →
  Γ ⊢ C [ liftAt D γ ]ₑ [ idₛ ◀ a [ γ ]ₑ ]ₑ ≡ⱼ C [ idₛ ◀ a ]ₑ [ γ ]ₑ
appFiberEq = fiberSubst

appNeutral : Γ ⊢ f ∷ Pi π D C → Γ ⊢ a ∷ D → NeutralAt Γ f (Pi π D C) e → NormalAt Γ a D (↓ w ∷ T) →
  NeutralAt Γ (f ∙[ π ] a) (C [ idₛ ◀ a ]ₑ) (NApp π e (↓ w ∷ T))
appNeutral {π = π} f a ne norm r = let
    g = wkSub r
    P = tmWfTy f
    D , C = piTyInversion P
    view = tyEqPiSubst P g
    f′ , rf , eqf = ne r
    a′ , ra , eqa = norm r
    eq = TmEqApp (proj₂ (tyEqWf view)) (TmEqConv eqf view) eqa
  in f′ ∙[ π ] a′ , RbNApp rf ra , TmEqTrans (TmEqAppSubst (TmApp f a) g) (TmEqConv eq (appFiberEq g D C a))

private
  fst₁Neutral : Γ ⊢ D → Γ ⊢ a ∷ Sig₁ D → NeutralAt Γ a (Sig₁ D) e → NeutralAt Γ (Fst a) D (NFst e)
  fst₁Neutral D p n r = let
      g = wkSub r
      b , rb , eq = n r
      proj = TmEqFst₁ (tySubst D g) (TmEqConv eq (tyEqSig₁Subst D g))
    in Fst b , RbNFst rb , TmEqTrans (TmEqFst₁Subst D p g) proj

  spliceNeutral : Γ ⊢ D → Γ ⊢ a ∷ LiftT D → NeutralAt Γ a (LiftT D) e → NeutralAt Γ (Splice a) D (NSplice e)
  spliceNeutral D p n r = let
      g = wkSub r
      b , rb , eq = n r
      proj = TmEqSplice (tySubst D g) (TmEqConv eq (tyEqLiftTSubst D g))
    in Splice b , RbNSplice rb , TmEqTrans (TmEqSpliceSubst D p g) proj

  forceNeutral : Γ ⊢ D → Γ ⊢ a ∷ U D → NeutralAt Γ a (U D) e → NeutralAt Γ (Force a) D (NForce e)
  forceNeutral D p n r = let
      g = wkSub r
      b , rb , eq = n r
      proj = TmEqForce (tySubst D g) (TmEqConv eq (tyEqUSuspend D g))
    in Force b , RbNForce rb , TmEqTrans (TmEqForceSubst D p g) proj

  fstNeutral : Γ ⊢ D → Γ ◁ D ⊢ C → Γ ⊢ a ∷ Sigma D C →
    NeutralAt Γ a (Sigma D C) e → NeutralAt Γ (Fst a) D (NFst e)
  fstNeutral D C p n r = let
      g = wkSub r
      b , rb , eq = n r
      proj = TmEqFst (tySubst D g) (tySubst C (liftSb g D)) (TmEqConv eq (tyEqSigmaSubst D C g))
    in Fst b , RbNFst rb , TmEqTrans (TmEqFstSubst D C p g) proj

  sndNeutral : Γ ⊢ D → Γ ◁ D ⊢ C → Γ ⊢ a ∷ Sigma D C →
    NeutralAt Γ a (Sigma D C) e → NeutralAt Γ (Snd a) (C [ idₛ ◀ Fst a ]ₑ) (NSnd e)
  sndNeutral D C p n r = let
      g = wkSub r
      b , rb , eq = n r
      D′ = tySubst D g
      C′ = tySubst C (liftSb g D)
      proj = TmEqSnd D′ C′ (TmEqConv eq (tyEqSigmaSubst D C g))
      head = TmFst D C p
      fiber = fiberEq D′ C′ (TmSubst head g) (TmEqFstSubst D C p g)
      conv = tyEqTrans (tyEqSym fiber) (fiberSubst g D C head)
    in Snd b , RbNSnd rb , TmEqTrans (TmEqSndSubst D C p g) (TmEqConv proj conv)

Reflects : ∀ {u s} {T : Dom s} {W′} → (p : T ~ W′ ∈ ⟦Univ⟧ u) → Set
Reflects {T = T} p = ∀ {Γ A a e} → e ~ e ∈ Ne → Γ ⊢ a ∷ A → RealTy p Γ A → NeutralAt Γ a A e →
  RealTm p Γ a A (↑ e ∷ T)

module FunctionReadback {u : Universe} {ι s} {π : Arrow ι s} {T W′ : Bound ι} {E F : Closure s} (dom : T ~ W′ ∈ ⟦Univ⟧ u)
  (cod : ∀ {v w} → v ~ w ∈ᵣ At.El u dom → Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ F ⟧⇐ [ w ]ₐ ⇝_) (PERUniv u))
  (reflectDom : Reflects dom) where

  private
    P = PERUnivPi {π = π} dom cod

  normal : Γ ⊢ f ∷ A → RealTy P Γ A → Observations.termShape (gluing P) Γ f A v → NormalAt Γ f A (↓ v ∷ VPi π T E)
  normal f A act {Δ} r = let
      D , C , view , d , family = typeData A r
      ⊢D = formed d
      ⊢C = proj₂ (piTyInversion (proj₂ (tyEqWf view)))
      s = wkExt (wkId (tyWfCtx ⊢D)) ⊢D
      x = ctxLength Δ
      var = TmVarᶻ ⊢D
      reflVar = varNe x
      arg = reflectDom reflVar var (typeWeak dom d s) (freshNeutral ⊢D)
      vx = Readback.reflectNe u dom reflVar
      h = ~-left (⟦El⟧ dom) vx
      fibers = cod h
      bodyTy = family s h arg
      extVar = SbEqExtVar var
      codId = tyEqTrans (tyEqSubst₂ ⊢C (proj₁ (sbEqWf extVar)) extVar) (tyEqSubstId ⊢C)
      body = typeChange (result fibers) codId bodyTy
      drop₁ = display ⊢D
      conv = wkTyComp (formed A) r s
      view′ = tyEqTrans (tyEqSym conv) (tyEqTrans (tyEqSubst₁ view drop₁) (tyEqPiSubst (proj₂ (tyEqWf view)) drop₁))
      fn = TmEqConv (TmEqSym (wkTmComp f r s)) conv
      liftDrop = liftSb drop₁ ⊢D
      sec = section (tySubst ⊢D drop₁) var
      coe = tyEqTrans (tyEqSubstSubst ⊢C liftDrop sec)
              (tyEqTrans (tyEqSubst₂ ⊢C (SbComp liftDrop sec) (liftDropEq ⊢D)) (tyEqSubstId ⊢C))
      v , ap , b = act (wkComp r s) h view′ fn arg body coe
      n , rb , _ = termReadback b (wkId (tmWfCtx (typed b)))
      eq = readAt (typed b) (termReadback b) rb
      eta = TmEqPiEta (TmTyConv (TmSubst f (wkSub r)) view)
    in Lam π n , RbLam ap (runₗ fibers) rb , tmEqConv' (TmEqTrans eta (TmEqLam eq)) view

-- The pair view supplies a representative of the type at this
-- weakening and realizers of its projections. Reassemble them by η.
singleNormal : ∀ {t} (dom : T ~ W′ ∈ ⟦Univ⟧ u) → Γ ⊢ a ∷ A →
  Observations.termShape (gluing (PERUnivSig₁ dom)) Γ a A t → NormalAt Γ a A (↓ t ∷ VSig₁ T)
singleNormal dom p act r = let
    q = TmSubst p (wkSub r)
    D , x , view , split , d = act r (tmEqRefl q)
    wk = wkId (tmWfCtx q)
    a , rb , _ = termReadback d wk
    eq = TmEqTuple₁ (readAt (typed d) (termReadback d) rb)
    eta = TmEqSig₁Eta (formed (gluedType d)) (TmTyConv q view)
  in Tuple₁ a , RbTuple₁ split rb , tmEqConv' (TmEqTrans eta eq) view

thunkNormal : ∀ {t} (dom : T ~ W′ ∈ ⟦Univ⟧ u) → Γ ⊢ a ∷ A →
  Observations.termShape (gluing (PERU dom)) Γ a A t → NormalAt Γ a A (↓ t ∷ VU T)
thunkNormal dom p act r = let
    q = TmSubst p (wkSub r)
    D , x , view , split , d = act r (tmEqRefl q)
    wk = wkId (tmWfCtx q)
    a , rb , _ = termReadback d wk
    eq = TmEqThunk (readAt (typed d) (termReadback d) rb)
    eta = TmEqUEta (formed (gluedType d)) (TmTyConv q view)
  in Thunk a , RbThunk split rb , tmEqConv' (TmEqTrans eta eq) view

pairNormal : ∀ {t} (dom : T ~ W′ ∈ ⟦Univ⟧ u)
  (cod : ∀ {v w} → v ~ w ∈ᵣ At.El u dom → Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ F ⟧⇐ [ w ]ₐ ⇝_) (PERUniv u)) →
  Γ ⊢ a ∷ A → Observations.termShape (gluing (PERUnivSigma dom cod)) Γ a A t →
  NormalAt Γ a A (↓ t ∷ VSigma T E)
pairNormal dom cod p act r = let
    q = TmSubst p (wkSub r)
    D , C , x , y , view , split , h , d , c = act r (tmEqRefl q)
    A , B = sigmaTyInversion (proj₂ (tyEqWf view))
    wk = wkId (tmWfCtx q)
    a , l , _ = termReadback d wk
    b , m , _ = termReadback c wk
    dl = readAt (typed d) (termReadback d) l
    cm = readAt (typed c) (termReadback c) m
    eq = TmEqTrans (TmEqSigmaEta A B (TmTyConv q view)) (TmEqPair A B dl cm)
  in Pair a b , RbPair split (runₗ (cod h)) l m , tmEqConv' eq view

reflect : ∀ {u s} {T : Dom s} {W′} → (p : T ~ W′ ∈ ⟦Univ⟧ u) → Reflects p
reflect PERUnivNat ne a A n = let
    conv = readTyAt (formed A) (quoteType A) RbNat
    g = realNeutral (TmTyConv a conv) (neutralEq (tmEqRefl a) conv n)
  in glueTm a A (λ r → let b , rb , eq = n r in b , RbNNat rb , eq) g
reflect PERUnivSig₀ ne p A n =
  glueTm p A (λ r → let b , rb , eq = n r in b , RbN₀ rb , eq) tt
reflect {u} {T = T} P@(PERUnivSig₁ dom) {Γ} {A} {a} {e} ne p realA n =
  glueTm p realA (singleNormal dom p act) act
  where
    act : Observations.termShape (gluing P) Γ a A (↑ e ∷ T)
    act r eq = let
        D , view , d = typeData realA r
        q = TmTyConv (proj₂ (tmEqWf eq)) view
        tail = neutralEq eq view (neutralWk p n r)
        f = TmFst₁ (formed d) q
        v = reflect dom (fstNe ne) f d (fst₁Neutral (formed d) q tail)
      in D , _ , view , ESingleN , v
reflect (PERUnivId _ _ _ _) ne a A n =
  glueTm a A (λ r → let b , rb , eq = n r in b , RbNId rb , eq) tt
reflect {u} {T = T} P@(PERUnivLift dom) {Γ} {A} {a} {e} ne p realA n =
  glueTm p realA (λ r → let b , rb , eq = n r in b , RbNLift rb , eq) act
  where
    act : Observations.termShape (gluing P) Γ a A (↑ e ∷ T)
    act r eq = let
        D , view , d = typeData realA r
        q = TmTyConv (proj₂ (tmEqWf eq)) view
        tail = neutralEq eq view (neutralWk p n r)
        f = TmSplice (formed d) q
        v = reflect dom (λ x → let b , rb , _ = ne x in Splice b , RbNSplice rb , RbNSplice rb) f d (spliceNeutral (formed d) q tail)
      in D , _ , view , ESpliceN , v
reflect {u} {T = T} P@(PERU dom) {Γ} {A} {a} {e} ne p realA n =
  glueTm p realA (thunkNormal dom p act) act
  where
    act : Observations.termShape (gluing P) Γ a A (↑ e ∷ T)
    act r eq = let
        D , view , d = typeData realA r
        q = TmTyConv (proj₂ (tmEqWf eq)) view
        tail = neutralEq eq view (neutralWk p n r)
        f = TmForce (formed d) q
        v = reflect dom (forceNe ne) f d (forceNeutral (formed d) q tail)
      in D , _ , view , EForceN , v
reflect {u} {T = T} P@(PERUnivSigma dom cod) {Γ} {A} {a} {e} ne p realA n =
  glueTm p realA (pairNormal dom cod p act) act
  where
    act : Observations.termShape (gluing P) Γ a A (↑ e ∷ T)
    act r eq = let
        D , C , view , d , family = typeData realA r
        Dty = formed d
        Cty = proj₂ (sigmaTyInversion (proj₂ (tyEqWf view)))
        q = TmTyConv (proj₂ (tmEqWf eq)) view
        tail = neutralEq eq view (neutralWk p n r)
        f = TmFst Dty Cty q
        x = reflect dom (fstNe ne) f d (fstNeutral Dty Cty q tail)
        h = ~-left (⟦El⟧ dom) (Readback.reflectNe u dom (fstNe ne))
        x′ = termChange dom (tmEqRefl f) (tyEqSym (tyEqSubstId Dty)) x
        c = family (wkId (tmWfCtx q)) h x′
        y = reflect (result (cod h)) (sndNe ne) (TmSnd Dty Cty q) c (sndNeutral Dty Cty q tail)
      in D , C , _ , _ , view , EPairN (runₗ (cod h)) , h , x , y
reflect (PERF _) ne p A n =
  glueTm p A (λ r → let b , rb , eq = n r in b , RbNFree rb , eq) (λ _ _ → pending)
reflect (PERUnivNe _) ne a A n = glueTm a A (λ r → let b , rb , eq = n r in b , RbNe rb , eq) tt
reflect (PERUnivUniv {j = j} lt) ne a A n = let
    conv = readTyAt (formed A) (quoteType A) RbUniv
    p = PERUnivNe {i = j} ne
    norm = glueTy (tyJdg (univ j) (TmTyConv a conv))
      (λ r → let b , rb , eq = n r
                 ty = tyEqTrans (tyEqSubst₁ conv (wkSub r)) (tyEqUSubst (wkSub r))
             in b , RbNTy rb , tyEqJdg (univ j) (TmEqConv eq ty)) tt
  in glueTm a A (λ r → let b , rb , eq = n r in b , RbTy (RbNTy rb) , eq) (p , toLower lt p norm)
reflect {u} {T = T} p@(PERUnivPi {π = π} dom cod) {Γ} {A} {f} {e} ne Γ⊢f∷A realA n =
  glueTm Γ⊢f∷A realA (FunctionReadback.normal {π = π} dom cod (reflect dom) Γ⊢f∷A realA action) action
  where
    action : Observations.termShape (gluing p) Γ f A (↑ e ∷ T)
    action r h view eq arg B conv = let
        fn = TmTyConv (proj₂ (tmEqWf eq)) view
        g = neutralEq eq view (neutralWk Γ⊢f∷A n r)
        ap = TmApp fn (typed arg)
        neutral = neutralEq (tmEqRefl ap) conv (appNeutral fn (typed arg) g (termReadback arg))
        fibers = cod h
        reflApp = λ k → let f , l , _ = ne k
                            a , rb , _ = Readback.readTerm u dom h k
                        in f ∙[ π ] a , RbNApp l rb , RbNApp l rb
      in _ , EAppN (runₗ fibers) , reflect (result fibers) reflApp (TmTyConv ap conv) B neutral
