{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Rules.Nat where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.TwoLevel.Semantics.Normal
import Otus.TwoLevel.Syntax.Typed.Presupposition.Fund as P
import Otus.TwoLevel.Semantics.Completeness.Fundamental as Model
import Otus.TwoLevel.Semantics.Completeness.Rules.Nat as NatModel
open import Otus.TwoLevel.Semantics.Completeness.Validity using (terms)
open import Otus.Semantics.Completeness.Relation.Evaluation using (module Related)
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.TwoLevel.Semantics.Completeness.Relation.Nat
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.TwoLevel.Semantics.Completeness.Relation.Neutral
open import Otus.TwoLevel.Semantics.Completeness.Relation.Interpretation
open import Otus.TwoLevel.Semantics.Soundness.Weakening
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Stability
open import Otus.TwoLevel.Semantics.Soundness.Reflection
open import Otus.TwoLevel.Semantics.Soundness.Nat
open import Otus.TwoLevel.Semantics.Soundness.Environment
open import Otus.TwoLevel.Semantics.Soundness.Rules.Universe
open import Otus.TwoLevel.Semantics.Soundness.Rules.Subst

open Product
open PropositionalEq
open GluedTy
open GluedTm
open Realizer

private
  variable
    Γ Δ Ξ : Context
    σ δ γ : Substitution
    A B a b c : Obj
    ρ : Env
    v w i T : Object

zeroTerm : ValidTerm Γ Zero Nat
zeroTerm env = let s = envTyped env
  in instanceTm ETmNat ETmZero (atNat (tyEqNatSubst s) (realZero (TmEqZeroSubst s)) PERZero)

succTerm : Γ ⊢ a ∷ Nat → ValidTerm Γ a Nat → ValidTerm Γ (Succ a) Nat
succTerm a f env with f env
... | instanceTm ETmNat run realizer = let
    s = envTyped env
    v = atCode (Layer.PERUnivNat {i = 0}) realizer
    n = realSucc (TmEqSuccSubst (TmSucc a) s) (termData v)
    h = coherentₗ (code realizer) (Layer.PERUnivNat {i = 0}) (member realizer)
  in instanceTm ETmNat (ETmSucc run) (atNat (tyEqNatSubst s) n (PERSuc h))

-- Lift a substitution through an object term and its computable realizer.
through : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Ξ ⊢ δ ⇒ Δ → GluedEnv Ξ Γ (σ ∘ δ) ρ →
  ⟦ A ⟧ ρ ⇝ T → Realizer Ξ a (A [ σ ]ₑ [ δ ]ₑ) v T → GluedEnv Ξ (Γ ◁ A) (lift 𝕠 σ ∘ δ ◀ a) (ρ ++ v)
through s A d base ty a = let
    a′ = changeReal (tmEqRefl (typed (glued a))) (tyEqSubstSubst A s d) a
  in envChange (SbEqSym (liftPair s A d (typed (glued a)))) (envExtend base A ty a′)

baseWeak : Δ ⊢ σ ⇒ Γ → Ξ ⊢ δ ⇒ Δ → GluedEnv Ξ Γ (σ ∘ δ) ρ → ∀ {Ω k} (r : Wk Ω k Ξ) →
  GluedEnv Ω Γ (σ ∘ (δ ∘ drop k)) ρ
baseWeak s d env r = envChange (SbEqCompAssoc s d (wkSub r)) (envWeak env r)

module Elim {Γ Δ : Context} {σ : Substitution} {ρ : Env} {A z b : Obj}
  (Aty : Γ ◁ Nat ⊢ A) (zeroTy : Γ ⊢ z ∷ A [ idₛ ◀ Zero ]ₑ)
  (stepTy : Γ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ)
  (motive : ValidType (Γ ◁ Nat) A) (baseCase : ValidTerm Γ z (A [ idₛ ◀ Zero ]ₑ))
  (stepCase : ValidTerm (Γ ◁ Nat ◁ A) b (A [ drop 2 ◀ Succ (Var 1) ]ₑ))
  (env : GluedEnv Δ Γ σ ρ) where

  s = envTyped env
  Γwf = sbWfCodomain s
  N = tyNat Γwf
  D = A [ lift 𝕠 σ ]ₑ
  z′ = z [ σ ]ₑ
  b′ = b [ lift 𝕠 (lift 𝕠 σ) ]ₑ
  liftS = liftSb s N
  lift²S = liftSb liftS Aty

  -- Substitution distributes over the eliminator, also over its two binders.
  abstract
    distributed : (Δ ◁ Nat ⊢ D) × (Δ ⊢ z′ ∷ D [ idₛ ◀ Zero ]ₑ) ×
      (Δ ◁ Nat ◁ D ⊢ b′ ∷ D [ drop 2 ◀ Succ (Var 1) ]ₑ)
    distributed = let
        eq = TmEqNatElimSubst (TmNatElim Aty zeroTy stepTy (TmZero Γwf)) s
        m , z , b , _ = natElimTmInversion (proj₂ (tmEqWf eq))
      in m , z , b

  Dty = proj₁ distributed
  zty = proj₁ (proj₂ distributed)
  bty = proj₂ (proj₂ distributed)

  record Fiber (Ξ : Context) (X : Obj) (w : Object) : Set where
    constructor fiber
    field
      {value} : Object
      {u} : Universe
      run : ⟦ A ⟧ ρ ++ w ⇝ value
      p : value ~ value ∈ ⟦Univ⟧ u
      real : RealTy p Ξ X

  open Fiber

  fiberChange : ∀ {X Y} → Ξ ⊢ X ≡ⱼ Y → Fiber Ξ X w → Fiber Ξ Y w
  fiberChange eq (fiber ty p t) = fiber ty p (typeChange p eq t)

  natArg : Ξ ⊢ δ ⇒ Δ → GluedEnv Ξ Γ (σ ∘ δ) ρ → NatReal Ξ a w → w ~ w ∈ ⟦Nat⟧ →
    GluedEnv Ξ (Γ ◁ Nat) (lift 𝕠 σ ∘ δ ◀ a) (ρ ++ w)
  natArg d tail n h = through s N d tail ETmNat (atNat (tyEqTrans (tyEqSubst₁ (tyEqNatSubst s) d) (tyEqNatSubst d)) n h)

  getFiber : Ξ ⊢ δ ⇒ Δ ◁ (Nat [ σ ]ₑ) → GluedEnv Ξ (Γ ◁ Nat) (lift 𝕠 σ ∘ δ) (ρ ++ w) → Fiber Ξ (D [ δ ]ₑ) w
  getFiber d tail = let instanceTy ty p t = motive tail
    in fiber ty p (typeChange p (tyEqSym (tyEqSubstSubst Aty liftS d)) t)

  natPair : Ξ ⊢ δ ⇒ Δ → Ξ ⊢ a ∷ Nat → Ξ ⊢ δ ◀ a ⇒ Δ ◁ (Nat [ σ ]ₑ)
  natPair d a = SbExt d (tySubst N s) (tmTyConv' a (tyEqTrans (tyEqSubst₁ (tyEqNatSubst s) d) (tyEqNatSubst d)))

  applyFiber : Ξ ⊢ δ ⇒ Δ → GluedEnv Ξ Γ (σ ∘ δ) ρ → NatReal Ξ a w → w ~ w ∈ ⟦Nat⟧ →
    Fiber Ξ (D [ δ ◀ a ]ₑ) w
  applyFiber d tail n h = getFiber (natPair d (natTyped n)) (natArg d tail n h)

  base = baseCase env
  zval = TermInstance.value base
  evalZ = TermInstance.evalTerm base

  baseAt : ∀ {X} → Ξ ⊢ δ ⇒ Δ → GluedEnv Ξ Γ (σ ∘ δ) ρ → (X₀ : Fiber Ξ X VZero) →
    Realizer Ξ (z′ [ δ ]ₑ) X zval (value X₀)
  baseAt d tail (fiber ty p X) with baseCase tail
  ... | instanceTm (ETmSubst (ESbExt ESbId ETmZero) ty′) runZ realizer
    with evalCong refl refl runZ evalZ | evalCong refl refl ty′ ty
  ... | refl | refl = let
      eq = TmEqSym (TmEqSubstSubst zeroTy s d)
      types = sameType (formed (gluedType (glued realizer))) (formed X) (quoteType (gluedType (glued realizer))) (quoteType X)
    in changeReal eq types realizer

  stepAt : ∀ {X} → (d : Ξ ⊢ δ ⇒ Δ ◁ (Nat [ σ ]ₑ)) → GluedEnv Ξ (Γ ◁ Nat) (lift 𝕠 σ ∘ δ) (ρ ++ w) →
    ⟦ A ⟧ ρ ++ w ⇝ T → Realizer Ξ a (D [ δ ]ₑ) i T → (XS : Fiber Ξ X (VSucc w)) →
    Σ[ y ∈ Object ] ⟦ b ⟧ ρ ++ w ++ i ⇝ y × Realizer Ξ (b′ [ δ ◀ a ]ₑ) X y (value XS)
  stepAt d tail ty ih XS = let
      e = through liftS Aty d tail ty ih
      t = stepCase e
      ext = SbExt d (tySubst Aty liftS) (typed (glued ih))
      eq = TmEqSym (TmEqSubstSubst stepTy lift²S ext)
      realizer = align (evalCong refl refl (advance (TermInstance.evalType t)) (run XS)) (TermInstance.realizer t)
      X = real XS
      types = sameType (formed (gluedType (glued realizer))) (formed X) (quoteType (gluedType (glued realizer))) (quoteType X)
    in _ , TermInstance.evalTerm t , changeReal eq types realizer
    where
      advance : ∀ {w i W′ : Object} → ⟦ A [ drop 2 ◀ Succ (Var 1) ]ₑ ⟧ ρ ++ w ++ i ⇝ W′ → ⟦ A ⟧ ρ ++ VSucc w ⇝ W′
      advance (ETmSubst (ESbExt (ESbDropₛ (ESbDropₛ ESbId)) (ETmSucc (ETmVarˢ ETmVarᶻ _))) p) = p

      align : ∀ {Ξ} {a X : Obj} {v T W′ : Object} → T ≡ W′ → Realizer Ξ a X v T → Realizer Ξ a X v W′
      align refl t = t

  private
    module NeutralAtDepth {a : Obj} {e : Neutral obj} (num : Δ ⊢ a ∷ Nat) (neu : NeutralAt Δ a Nat e)
      {Ξ : Context} {k : ℕ} (r : Wk Ξ k Δ) where
      d = wkSub r
      tail = envWeak env r
      Ξwf = sbWfCtx d
      N′ = tyNat Ξwf
      NΔ = tyNat (sbWfCodomain d)
      one = wkExt (wkId Ξwf) N′
      r₁ = wkSub one
      d₁ = SbComp d r₁
      x = ctxLength Ξ
      fresh = varNe {𝕠} x
      var₀ = natVarᶻ Ξwf
      varN = realNeutral var₀ (neutralEq (tmEqRefl (TmVarᶻ N′)) (tyEqNatSubst r₁) (freshNeutral N′))
      varH = PERNatRefl fresh
      e₁ = natArg d₁ (baseWeak s d tail one) varN varH
      lδ = natPair d₁ var₀
      M = getFiber lδ e₁
      Mty = formed (real M)
      readM = quoteType (real M) (wkId (tyWfCtx Mty))
      Nf = proj₁ readM
      rbM = proj₁ (proj₂ readM)
      eqM = readTyAt Mty (quoteType (real M)) rbM

      zf = applyFiber d tail (realZero (tmEqRefl (TmZero Ξwf))) PERZero
      zConv = instantiateFamily d NΔ Dty (tmTyConv' (TmZero Ξwf) (tyEqNatSubst d))
      Z = fiberChange (tyEqSym zConv) zf
      zr = glued (baseAt d tail Z)
      readZ = termReadback zr (wkId Ξwf)
      zn = proj₁ readZ
      rbZ = proj₁ (proj₂ readZ)
      eqZ = readAt (typed zr) (termReadback zr) rbZ

      next = wkExt (wkId (tyWfCtx Mty)) Mty
      wk = wkSub next
      two = wkExt one Mty
      wk₂ = wkSub two
      Λwf = ctxExt Mty
      var₁ = natVarˢ var₀ Mty
      weakN = natRealWk varN next
      varEq = TmEqConv (TmEqSubstVarDrop var₀ wk) (tyEqNatSubst wk)
      succN = realSucc (tmEqRefl (TmSucc var₁)) (natRealEq (TmEqSym varEq) weakN)
      sf = applyFiber (SbComp d wk₂) (baseWeak s d tail two) succN (PERSuc varH)
      succTy = tmTyConv' (TmSucc var₁) (tyEqTrans (tyEqSubst₁ (tyEqNatSubst d) wk₂) (tyEqNatSubst wk₂))
      sConv = familySubst d NΔ Dty wk₂ succTy
      S = fiberChange (tyEqSym sConv) sf

      ihNe = varNe {𝕠} (suc x)
      pM = p M
      ihData = reflect pM ihNe (TmVarᶻ Mty) (typeWeak pM (real M) next) (freshNeutral Mty)
      ih = realizes pM (Readback.reflectNe (u M) pM ihNe) ihData
      ih′ = changeReal (tmEqRefl (typed ihData)) (tyEqSubstSubst (tySubst Aty liftS) lδ wk) ih
      step = stepAt (SbComp lδ wk) (baseWeak liftS lδ e₁ next) (run M) ih′ S
      sy = proj₁ (proj₂ step)
      sr = glued (proj₂ (proj₂ step))
      readS = termReadback sr (wkId Λwf)
      sn = proj₁ readS
      rbS = proj₁ (proj₂ readS)
      eqS = readAt (typed sr) (termReadback sr) rbS

      readN = neu r
      cnf = proj₁ readN
      rbN = proj₁ (proj₂ readN)
      nc = proj₂ (proj₂ readN)
      eqN = TmEqConv nc (tyEqNatSubst d)
      cn = TmEqNatElim eqM eqZ eqS eqN
      dist = TmEqNatElimSubst (TmNatElim Dty zty bty num) d
      conv = appFiberEq d NΔ Dty num
      result : Σ[ n ∈ Obj ] ⌈ NNatElim (⟨ A ⟩ ρ) zval (⟨ b ⟩ ρ) e ⌉ⁿ (ctxLength Ξ) ≡ᵣ n ×
        Ξ ⊢ NatElim D z′ b′ a [ drop k ]ₑ ≡ⱼ n ∷ D [ idₛ ◀ a ]ₑ [ drop k ]ₑ
      result = NatElim Nf zn sn cnf ,
        RbNNatElim (EClosure₁ (run M)) rbM (EClosure₁ (run Z)) rbZ
          (EClosure₁ (run S)) (EClosure₂ sy) rbS rbN ,
        TmEqTrans dist (TmEqConv cn conv)

  neutralRead : ∀ {a e} → Δ ⊢ a ∷ Nat → NeutralAt Δ a Nat e →
    NeutralAt Δ (NatElim D z′ b′ a) (D [ idₛ ◀ a ]ₑ) (NNatElim (⟨ A ⟩ ρ) zval (⟨ b ⟩ ρ) e)
  neutralRead num neu r = NeutralAtDepth.result num neu r

  neutralSelf : ∀ {e} → e ~ e ∈ Ne → NNatElim (⟨ A ⟩ ρ) zval (⟨ b ⟩ ρ) e ~ NNatElim (⟨ A ⟩ ρ) zval (⟨ b ⟩ ρ) e ∈ Ne
  neutralSelf {e} n = let
      z = proj₂ (Model.validTerm (P.tmFund zeroTy)) (envMember env)
      module M = NatModel.Cases (proj₂ (Model.validType (P.tyFund Aty))) z
        (proj₂ (Model.validTerm (P.tmFund stepTy))) (envMember env)
      move : ∀ {l r} → l ≡ zval → NNatElim (⟨ A ⟩ ρ) l (⟨ b ⟩ ρ) e ~ r ∈ Ne →
        NNatElim (⟨ A ⟩ ρ) zval (⟨ b ⟩ ρ) e ~ NNatElim (⟨ A ⟩ ρ) zval (⟨ b ⟩ ρ) e ∈ Ne
      move = λ { refl p k → let a , l , _ = p k in a , l , l }
    in move (evalCong refl refl (Related.runₗ (terms z)) evalZ) (M.elimNe n)

  id = SbId (sbWfCtx s)
  tailId = envChange (SbEqSym (SbEqIdᵣ s id)) env

  congruence : ∀ {a c} → Δ ⊢ a ≡ⱼ c ∷ Nat → Δ ⊢ NatElim D z′ b′ a ≡ⱼ NatElim D z′ b′ c ∷ D [ idₛ ◀ a ]ₑ
  congruence eq = TmEqNatElim (tyEqRefl Dty) (tmEqRefl zty) (tmEqRefl bty) eq

  congruenceTy : ∀ {a c} → Δ ⊢ a ≡ⱼ c ∷ Nat → Δ ⊢ D [ idₛ ◀ a ]ₑ ≡ⱼ D [ idₛ ◀ c ]ₑ
  congruenceTy eq = tyEqSubst₂ Dty (section (tyNat (sbWfCtx s)) (proj₁ (tmEqWf eq))) (sectionEq (tyNat (sbWfCtx s)) eq)

  eliminate : ∀ {a w} → NatReal Δ a w → w ~ w ∈ ⟦Nat⟧ → (X : Fiber Δ (D [ idₛ ◀ a ]ₑ) w) →
    Σ[ y ∈ Object ] NatElim⟨ ⟨ A ⟩ ρ ∣ zval ∣ ⟨ b ⟩ ρ ∣ w ⟩⇝ y × Realizer Δ (NatElim D z′ b′ a) (D [ idₛ ◀ a ]ₑ) y (value X)
  eliminate (realZero Δ⊢a≡Z) PERZero X = let
      real-z = baseAt id tailId X
      Δ⊢elimZ≡z = TmEqNatElimZero Dty zty bty
      Δ⊢elimZ≡z[id] = tmEqConv' (TmEqTrans Δ⊢elimZ≡z (TmEqSym (TmEqSubstId zty))) (congruenceTy Δ⊢a≡Z)
      Δ⊢elim≡z[id] = TmEqTrans (congruence Δ⊢a≡Z) Δ⊢elimZ≡z[id]
    in _ , ENatElimZero , changeReal (TmEqSym Δ⊢elim≡z[id]) (tyEqRefl (formed (real X))) real-z
  eliminate (realSucc Δ⊢a≡Sc real-c) (PERSuc v~v) X = let
      fiber-c = applyFiber id tailId real-c v~v
      y , elim-c⇝y , ih = eliminate real-c v~v fiber-c
      Δ⊢c∷Nat = natTyped real-c
      y′ , ⟦b⟧⇝y′ , real-step =
        stepAt (natPair id Δ⊢c∷Nat) (natArg id tailId real-c v~v) (run fiber-c) ih X
      Δ⊢elimSc≡step = TmEqNatElimSucc Dty zty bty Δ⊢c∷Nat
      Δ⊢elim≡step = TmEqTrans (congruence Δ⊢a≡Sc) (tmEqConv' Δ⊢elimSc≡step (congruenceTy Δ⊢a≡Sc))
    in y′ , ENatElimSucc elim-c⇝y (EClosure₂ ⟦b⟧⇝y′) ,
       changeReal (TmEqSym Δ⊢elim≡step) (tyEqRefl (formed (real X))) real-step
  eliminate (realNeutral Δ⊢a∷Nat neutral-a) (PERNatRefl n~n) X = let
      elim~elim = neutralSelf n~n
      Δ⊢elim = TmNatElim Dty zty bty Δ⊢a∷Nat
      real-elim = reflect (p X) elim~elim Δ⊢elim (real X) (neutralRead Δ⊢a∷Nat neutral-a)
    in _ , ENatElimN (EClosure₁ (run X)) , realizes (p X) (Readback.reflectNe (u X) (p X) elim~elim) real-elim

natElimTerm : Γ ◁ Nat ⊢ A → Γ ⊢ a ∷ A [ idₛ ◀ Zero ]ₑ → Γ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ →
  Γ ⊢ c ∷ Nat → ValidType (Γ ◁ Nat) A → ValidTerm Γ a (A [ idₛ ◀ Zero ]ₑ) →
  ValidTerm (Γ ◁ Nat ◁ A) b (A [ drop 2 ◀ Succ (Var 1) ]ₑ) → ValidTerm Γ c Nat →
  ValidTerm Γ (NatElim A a b c) (A [ idₛ ◀ c ]ₑ)
natElimTerm Γ◁ℕ⊢A Γ⊢base Γ◁ℕ◁A⊢step Γ⊢c∷Nat Γ◁ℕ⊨A Γ⊨base Γ◁ℕ◁A⊨step Γ⊨c∷Nat env with Γ⊨c∷Nat env
...| instanceTm ETmNat ⟦c⟧⇝w arg = let
    module R = Elim Γ◁ℕ⊢A Γ⊢base Γ◁ℕ◁A⊢step Γ◁ℕ⊨A Γ⊨base Γ◁ℕ◁A⊨step env
    real-c = termData (atCode (Layer.PERUnivNat {i = 0}) arg)
    w~w = coherentₗ (code arg) (Layer.PERUnivNat {i = 0}) (member arg)
    fiber-c = R.applyFiber R.id R.tailId real-c w~w
    y , elim-c⇝y , real-elim = R.eliminate real-c w~w fiber-c
    Δ⊢σ⇒Γ = envTyped env
    fiberEq = appFiberEq Δ⊢σ⇒Γ R.N Γ◁ℕ⊢A Γ⊢c∷Nat
    elimSubst = TmEqNatElimSubst (TmNatElim Γ◁ℕ⊢A Γ⊢base Γ◁ℕ◁A⊢step Γ⊢c∷Nat) Δ⊢σ⇒Γ
  in instanceTm (ETmSubst (ESbExt ESbId ⟦c⟧⇝w) (R.Fiber.run fiber-c)) (ETmNatElim R.evalZ ⟦c⟧⇝w elim-c⇝y)
       (changeReal (tmEqConv' (TmEqSym elimSubst) fiberEq) fiberEq real-elim)
