{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Reflection where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Univ
open import Otus.Semantics.Completeness.Relation.Neutral
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Interpretation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Soundness.Weakening
open import Otus.Semantics.Soundness.Relation
open import Otus.Semantics.Soundness.Stability
open import Otus.Semantics.Soundness.Nat

open Product
open PropositionalEq
open Related
open GluedTy
open GluedTm
open Layer using (PERUnivId; PERUnivNat; PERUnivPi; PERUnivNe; PERUnivUniv)
open Unit

private
  variable
    Γ Δ : Context
    A B C D a f : Term
    u : Universe
    T U v w : Value
    E F : Closure
    e : Neutral
    γ : Substitution

appFiberEq : Γ ⊢ γ ⇒ Δ → Δ ⊢ D → Δ ◁ D ⊢ C → Δ ⊢ a ∷ D →
  Γ ⊢ C [ lift γ ]ₑ [ idₛ ◀ a [ γ ]ₑ ]ₑ ≡ⱼ C [ idₛ ◀ a ]ₑ [ γ ]ₑ
appFiberEq g D C a = let
    liftG = liftSb g D
    sec = section (tySubst D g) (TmSubst a g)
  in tyEqTrans (tyEqSubstSubst C liftG sec)
       (tyEqTrans (tyEqSubst₂ C (SbComp liftG sec) (liftSectionCommute g D a))
                  (tyEqSym (tyEqSubstSubst C (section D a) g)))

appNeutral : Γ ⊢ f ∷ Pi D C → Γ ⊢ a ∷ D → NeutralAt Γ f (Pi D C) e → NormalAt Γ a D (↓ w ∷ T) →
  NeutralAt Γ (f ∙ a) (C [ idₛ ◀ a ]ₑ) (NApp e (↓ w ∷ T))
appNeutral f a ne val r = let
    g = wkSub r
    P = tmWfTy f
    D , C = piTyInversion P
    view = tyEqPiSubst P g
    f′ , rf , eqf = ne r
    a′ , ra , eqa = val r
    eq = TmEqApp (proj₂ (tyEqWf view)) (TmEqConv eqf view) eqa
  in f′ ∙ a′ , RbNApp rf ra , TmEqTrans (TmEqAppSubst (TmApp f a) g) (TmEqConv eq (appFiberEq g D C a))

Reflects : ∀ {u T U} → (p : T ~ U ∈ ⟦Univ⟧ u) → Set
Reflects {T = T} p = ∀ {Γ A a e} → e ~ e ∈ Ne → Γ ⊢ a ∷ A → RealTy p Γ A → NeutralAt Γ a A e →
  RealTm p Γ a A (↑ e ∷ T)

module FunctionReadback {u : Universe} {T U : Value} {E F : Closure} (dom : T ~ U ∈ ⟦Univ⟧ u)
  (cod : ∀ {v w} → v ~ w ∈ᵣ At.El u dom → Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ F ⟧⇐ [ w ]ₐ ⇝_) (PERUniv u))
  (reflectDom : Reflects dom) where

  private
    P = PERUnivPi dom cod

  normal : Γ ⊢ f ∷ A → RealTy P Γ A → Observations.termShape (gluing P) Γ f A v → NormalAt Γ f A (↓ v ∷ VPi T E)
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
    in Lam n , RbLam ap (runₗ fibers) rb , tmEqConv' (TmEqTrans eta (TmEqLam eq)) view

reflect : ∀ {u T U} → (p : T ~ U ∈ ⟦Univ⟧ u) → Reflects p
reflect (PERUnivId _ _ _ _) ne a A n =
  glueTm a A (λ r → let b , rb , eq = n r in b , RbNId rb , eq) tt
reflect PERUnivNat ne a A n = let
    conv = readTyAt (formed A) (quoteType A) RbNat
    g = realNeutral (TmTyConv a conv) (neutralEq (tmEqRefl a) conv n)
  in glueTm a A (λ r → let b , rb , eq = n r in b , RbNNat rb , eq) g
reflect (PERUnivNe _) ne a A n = glueTm a A (λ r → let b , rb , eq = n r in b , RbNe rb , eq) tt
reflect (PERUnivUniv {j = j} lt) ne a A n = let
    conv = readTyAt (formed A) (quoteType A) RbUniv
    p = PERUnivNe {i = j} ne
    val = glueTy (tyJdg (univ j) (TmTyConv a conv))
      (λ r → let b , rb , eq = n r
                 ty = tyEqTrans (tyEqSubst₁ conv (wkSub r)) (tyEqUSubst (wkSub r))
             in b , RbNTy rb , tyEqJdg (univ j) (TmEqConv eq ty)) tt
  in glueTm a A (λ r → let b , rb , eq = n r in b , RbTy (RbNTy rb) , eq) (p , toLower lt p val)
reflect {u} {T} p@(PERUnivPi dom cod) {Γ} {A} {f} {e} ne Γ⊢f∷A realA n =
  glueTm Γ⊢f∷A realA (FunctionReadback.normal dom cod (reflect dom) Γ⊢f∷A realA action) action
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
                        in f ∙ a , RbNApp l rb , RbNApp l rb
      in _ , EAppN (runₗ fibers) , reflect (result fibers) reflApp (TmTyConv ap conv) B neutral
