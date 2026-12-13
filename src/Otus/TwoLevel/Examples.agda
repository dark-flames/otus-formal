{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Examples where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.TwoLevel.Bridge
open import Otus.TwoLevel.Computation
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness using (completeness)
open import Otus.TwoLevel.Semantics.Soundness using (correctness; correctnessTy)

-- All examples use this same syntax, context and normalization theorem.
import Otus.TwoLevel.Examples.Nat
import Otus.TwoLevel.Examples.Identity
import Otus.TwoLevel.Examples.Sigma
import Otus.TwoLevel.Examples.Computation

open Product
open PropositionalEq using (_≡_; refl; ≡-trans)
open Empty

private
  variable
    Ξ Φ : Context
    σ : Substitution

  same : ∀ {s} {a b A x y : Tm s} → Ξ ⊢ a ≡ⱼ b ∷ A →
    Ξ ⊢ a ∷ A ⇓ x → Ξ ⊢ b ∷ A ⇓ y → x ≡ y
  same eq l r with completeness eq
  ... | _ , (p , q) , _ = ≡-trans (nbeDet l p) (nbeDet q r)

-- Neither conversion nor cumulativity can change the stage of a variable.
-- An intervening binder counts as one position, regardless of its stage.
module Isolation where
  noObject : ∀ {A : Val} {T : Obj} → Ξ ◁ A ⊢ Var 0 ∷ T → ⊥
  noObject (TmTyConv t _) = noObject t
  noObject (TmCum t) = noObject t

  noValue : ∀ {A : Obj} {T : Val} → Ξ ◁ A ⊢ Var 0 ∷ T → ⊥
  noValue (TmTyConv t _) = noValue t
  noValue (TmCum t) = noValue t

  noSkippedObject : ∀ {ι} {B : Entry ι} {A : Val} {T : Obj} → Ξ ◁ A ◁ B ⊢ Var 1 ∷ T → ⊥
  noSkippedObject (TmVarˢ t _) = noObject t
  noSkippedObject (TmTyConv t _) = noSkippedObject t
  noSkippedObject (TmCum t) = noSkippedObject t

  noSkippedValue : ∀ {ι} {B : Entry ι} {A : Obj} {T : Val} → Ξ ◁ A ◁ B ⊢ Var 1 ∷ T → ⊥
  noSkippedValue (TmVarˢ t _) = noValue t
  noSkippedValue (TmTyConv t _) = noSkippedValue t
  noSkippedValue (TmCum t) = noSkippedValue t

-- At any telescope, a neutral code reads back as a neutral, whereas
-- its splice followed by quotation must read back with a Quote head.
noQuoteEta : ∀ {Θ : Tele 𝕠} {a ρ n T} → ↑ Ξ ⇝ ρ → ⟦ a ⟧ ρ ⇝ ↑ n ∷ VLift T →
  Ξ ⊢ Quote (Splice a) ≡ⱼ a ∷ Lift Θ → ⊥
noQuoteEta ctx run eq with completeness eq
... | _ , (nbe _ _ (ETmLift _) (ETmQuote _) (RbQuote _) , nbe ctx′ _ (ETmLift _) v rb) , _
  with evalCong refl (evalCtxCong refl ctx ctx′) run v
... | refl with rb
... | RbNLift ()

module EmptyCode where
  C = Lift εₜ
  Γ = ε ◁ C
  a = Var {𝕞} 0
  ρ = [] ++ (↑ NVar 0 ∷ VLift VSig₀)

  code : ε ⊢ C
  code = tyRussel (LiftForm (TeleEmpty {u = univ₀} CEmp))

  openCode : Γ ⊢ a ∷ C
  openCode = let
      d = display code
      eq = LiftSubst (TeleEmpty {u = univ₀} CEmp) d
    in TmTyConv (TmVarᶻ code) (tyEqRussel eq)

  opened : Γ ⊢ Splice a ∷ Sig₀
  opened = SpliceElim (TeleEmpty {u = univ₀} (ctxExt code)) openCode

  ctx : ↑ Γ ⇝ ρ
  ctx = ECExt ECEmpty (ETmLift ETmSig₀) ESEmpty

  stuck : Γ ⊢ Splice a ∷ Sig₀ ⇓ Splice a
  stuck = nbe ctx (ESExt ESEmpty) ETmSig₀ (ETmSplice ETmVarᶻ ESpliceN) (RbN₀ (RbNSplice RbNVar))

  noEmptyEta : Γ ⊢ Splice a ≡ⱼ Tuple₀ ∷ Sig₀ → ⊥
  noEmptyEta eq with () ← same eq stuck (nbe ctx (ESExt ESEmpty) ETmSig₀ ETmTuple₀ RbTuple₀)

  noEta : Γ ⊢ Quote (Splice a) ≡ⱼ a ∷ C → ⊥
  noEta = noQuoteEta {Θ = εₜ} ctx ETmVarᶻ

-- The binders, in order, are a function, an open code and an object.
-- The function type was evaluated in [] and the code in a singleton
-- environment. Neither length is the readback depth in Γ.
module Mixed where
  O = Sig₀ {𝕠}
  P = Pi object O O
  Θ = O ▷ εₜ
  C = Lift Θ
  R = F C εₜ

  Φ₀ = ε ◁ P
  Δ = Φ₀ ◁ C
  Γ = Δ ◁ O

  one : ⊢ Ξ → Ξ ⊢ₜ Θ ∈ᵤ univ₀
  one wf = TeleCons (TmSig₀ wf) (TeleEmpty (ctxExt (tySig₀ wf)))

  code : ⊢ Ξ → Ξ ⊢ C
  code wf = tyRussel (LiftForm (one wf))

  codeSub : Ξ ⊢ σ ⇒ Φ → Ξ ⊢ C [ σ ]ₑ ≡ⱼ C
  codeSub g = tyEqRussel (TmEqTrans (LiftSubst (one (sbWfCodomain g)) g)
    (TmEqLiftT (TmEqSig₁ (TmEqSig₀Subst g))))

  resultSub : Ξ ⊢ σ ⇒ Φ → Ξ ⊢ R [ σ ]ₑ ≡ⱼ R
  resultSub g = tyEqTrans (tyEqFreeSubst (code (sbWfCodomain g)) g) (tyEqFree (codeSub g))

  argument : ⊢ Ξ → Ξ ⊢ₜ (C ▷ εₜ) ∈ᵤ univ₀
  argument wf = TeleCons (LiftForm (one wf)) (TeleEmpty (ctxExt (code wf)))

  function : ε ⊢ P
  function = tyPi (tySig₀ CEmp) (tySig₀ (ctxExt (tySig₀ CEmp)))

  wf₀ : ⊢ Φ₀
  wf₀ = ctxExt function

  wfΔ : ⊢ Δ
  wfΔ = ctxExt (code wf₀)

  wf : ⊢ Γ
  wf = ctxExt (tySig₀ wfΔ)

  objVar : Γ ⊢ Var 0 ∷ O
  objVar = TmTyConv (TmVarᶻ (tySig₀ wfΔ)) (tyEqSig₀Subst (display (tySig₀ wfΔ)))

  metaVar : Γ ⊢ Var 1 ∷ C
  metaVar = let
      d = display (tySig₀ wfΔ)
      p = TmVarˢ (TmVarᶻ (code wf₀)) (tySig₀ wfΔ)
    in TmTyConv p (tyEqTrans (tyEqSubst₁ (codeSub (display (code wf₀))) d) (codeSub d))

  vP = VPi object VSig₀ (⟨ O ⟩ [])
  vC = VLift (VSig₁ VSig₀)
  fn = ↑ NVar 0 ∷ vP
  vn = ↑ NVar 1 ∷ vC
  x = ↑ NVar 2 ∷ VSig₀ {𝕠}
  ρ₀ = [] ++ fn
  ρΔ = ρ₀ ++ vn
  ρ = ρΔ ++ x

  ctx₀ : ↑ Φ₀ ⇝ ρ₀
  ctx₀ = ECExt ECEmpty (ETmPi ETmSig₀ O) ESEmpty

  runCode : ∀ {θ} → ⟦ C ⟧ θ ⇝ vC
  runCode = ETmLift (ETmSig₁ ETmSig₀)

  ctxΔ : ↑ Δ ⇝ ρΔ
  ctxΔ = ECExt ctx₀ runCode (ESExt ESEmpty)

  ctx : ↑ Γ ⇝ ρ
  ctx = ECExt ctxΔ ETmSig₀ (ESExt (ESExt ESEmpty))

  depth : ∥ ρ ∥≡ 3
  depth = ESExt (ESExt (ESExt ESEmpty))

  -- A lifted singleton expands on the object side only.
  a = Var {𝕞} 1
  headOfSplice = Fst (Splice a)

  readOpen : Γ ⊢ a ∷ C ⇓ a
  readOpen = nbe ctx depth runCode (ETmVarˢ ETmVarᶻ x) (RbNLift RbNVar)

  openTuple : Γ ⊢ Splice a ∷ Sig Θ
  openTuple = SpliceElim (one wf) metaVar

  readSplice : Γ ⊢ Splice a ∷ Sig Θ ⇓ Tuple₁ headOfSplice
  readSplice = nbe ctx depth (ETmSig₁ ETmSig₀) (ETmSplice (ETmVarˢ ETmVarᶻ x) ESpliceN)
    (RbTuple₁ ESingleN (RbN₀ (RbNFst (RbNSplice RbNVar))))

  expand : Γ ⊢ Splice a ≡ⱼ Tuple₁ headOfSplice ∷ Sig Θ
  expand = correctness openTuple readSplice

  last : Γ ⊢ Tail (Splice a) 0 ∷ O ⇓ Tuple₀
  last = nbe ctx depth ETmSig₀ (ETmSnd (ETmSplice (ETmVarˢ ETmVarᶻ x) ESpliceN) ESingleN) RbTuple₀

  readRequote : Γ ⊢ Quote (Splice a) ∷ C ⇓ Quote (Tuple₁ headOfSplice)
  readRequote = nbe ctx depth runCode (ETmQuote (Nbe.evalTm readSplice)) (RbQuote (Nbe.readback readSplice))

  noEta : Γ ⊢ Quote (Splice a) ≡ⱼ a ∷ C → ⊥
  noEta = noQuoteEta {Θ = Θ} ctx (ETmVarˢ ETmVarᶻ x)

  -- The captured type closure has depth zero. After crossing o,m,o
  -- and the fresh η binder, the old function has index 3, the new
  -- argument has index 0. Both are quoted inside a singleton tuple.
  module FunctionField where
    t = Var {𝕠} 2
    Q = P [ drop 1 ]ₑ [ drop 1 ]ₑ [ drop 1 ]ₑ
    shape = Q ▷ εₜ
    eta = Lam object ((t [ drop 1 ]ₑ) ∙[ object ] Var 0)
    nf = Lam object (Var 3 ∙[ object ] Var 0)

    original : Γ ⊢ t ∷ Q
    original = TmVarˢ (TmVarˢ (TmVarᶻ function) (code wf₀)) (tySig₀ wfΔ)

    stable : Ξ ⊢ σ ⇒ ε → Ξ ⊢ P [ σ ]ₑ ≡ⱼ P
    stable g = let
        d = tySig₀ {ι = 𝕠} CEmp
        dom = tyEqSig₀Subst g
        cod = tyEqSig₀Subst (liftSb g d)
      in tyEqTrans (tyEqPiSubst function g) (tyEqPi (proj₁ (tyEqWf dom)) dom cod)

    conversion : Γ ⊢ Q ≡ⱼ P
    conversion = let
        s = display function
        g = display (code wf₀)
        h = display (tySig₀ {ι = 𝕠} wfΔ)
        sg = SbComp s g
        oneStep = tyEqSubst₁ (tyEqSubstSubst function s g) h
      in tyEqTrans oneStep (tyEqTrans (tyEqSubstSubst function sg h) (stable (SbComp sg h)))

    equal : Γ ⊢ Quote (Tuple₁ t) ≡ⱼ Quote (Tuple₁ eta) ∷ Lift shape
    equal = QuoteCong {Θ = shape} (TmEqTuple₁
      (tmEqConv' (TmEqPiEta (TmTyConv original conversion)) conversion))

    carrier : ⟦ Lift shape ⟧ ρ ⇝ VLift (VSig₁ vP)
    carrier = ETmLift (ETmSig₁ (ETmSubst (ESbDropₛ ESbId) (ETmSubst (ESbDropₛ ESbId)
      (ETmSubst (ESbDropₛ ESbId) (ETmPi ETmSig₀ O)))))

    lookup : ⟦ t ⟧ ρ ⇝ fn
    lookup = ETmVarˢ (ETmVarˢ ETmVarᶻ vn) x

    readShort : Γ ⊢ Quote (Tuple₁ t) ∷ Lift shape ⇓ Quote (Tuple₁ nf)
    readShort = nbe ctx depth carrier (ETmQuote (ETmTuple₁ lookup))
      (RbQuote (RbTuple₁ ESingle (RbLam (EAppN (EClosure₁ ETmSig₀)) (EClosure₁ ETmSig₀)
        (RbN₀ (RbNApp RbNVar (RbN₀ RbNVar))))))

    readLong : Γ ⊢ Quote (Tuple₁ eta) ∷ Lift shape ⇓ Quote (Tuple₁ nf)
    readLong = nbe ctx depth carrier (ETmQuote (ETmTuple₁ ETmLam))
      (RbQuote (RbTuple₁ ESingle (RbLam
        (EAppBeta (EClosure₁ (ETmApp (ETmSubst (ESbDropₛ ESbId) lookup) ETmVarᶻ
          (EAppN (EClosure₁ ETmSig₀))))) (EClosure₁ ETmSig₀)
        (RbN₀ (RbNApp RbNVar (RbN₀ RbNVar))))))

  -- Work under the last object binder of Γ. A meta function takes
  -- code for this object, sequences its return and re-quotes the
  -- spliced field under the two additional meta binders.
  module Generator where
    q = Quote (Tuple₁ (Var 0))
    r = Quote (Tuple₁ (Fst (Splice (Var 0))))
    body = Return r εᵣ
    sequence = Let C εₜ R (Return (Var 0) εᵣ) body
    generator = CLam εₜ sequence
    program = CApp generator q εᵣ

    scoped : Γ ⊢ q ∷ Lift (O [ drop 1 ]ₑ ▷ εₜ)
    scoped = TmQuote (TmTuple₁ (TmVarᶻ (tySig₀ wfΔ)))

    input : Γ ⊢ q ∷ C
    input = QuoteIntro {Θ = Θ} (TmTuple₁ objVar)

    inputFields : Γ ⊢ᵣ (q ▹ εᵣ) ∷ (C ▷ εₜ)
    inputFields = RecCons (argument wf) input (RecEmpty wf)

    top : ⊢ Ξ → Ξ ◁ C ⊢ Var 0 ∷ C
    top w = TmTyConv (TmVarᶻ (code w)) (codeSub (display (code w)))

    wf₁ : ⊢ Γ ◁ C
    wf₁ = ctxExt (code wf)

    wf₂ : ⊢ Γ ◁ C ◁ C
    wf₂ = ctxExt (code wf₁)

    repackage : Γ ◁ C ◁ C ⊢ r ∷ C
    repackage = TmQuote (TmTuple₁ (TmFst₁ (tySig₀ wf₂) (SpliceElim (one wf₂) (top wf₁))))

    continuation : Γ ◁ C ◁ C ⊢ body ∷ R [ drop 1 ]ₑ
    continuation = tmTyConv' (TmRet repackage) (resultSub (display (code wf₁)))

    sequenceTyped : Γ ◁ C ⊢ sequence ∷ R
    sequenceTyped = TmLet (argument wf₁) (TmRet (top wf)) (tyFree (code wf₁)) continuation

    functionTyped : Γ ⊢ generator ∷ CompPi C εₜ R
    functionTyped = TmCLam (argument wf) sequenceTyped

    programTyped : Γ ⊢ program ∷ R
    programTyped = TmTyConv (TmCApp (tyFree (code wf₁)) functionTyped inputFields)
      (resultSub (section (code wf) input))

    beta : Γ ⊢ Splice q ≡ⱼ Tuple₁ (Var 0) ∷ Sig Θ
    beta = SpliceBeta {Θ = Θ} (TmTuple₁ objVar)

    -- Substitute across the new meta binder in all three bridge rules.
    g : Γ ◁ C ⊢ drop 1 ⇒ Γ
    g = display (code wf)

    liftAcross : Γ ◁ C ⊢ C [ drop 1 ]ₑ ≡ⱼ Lift (Θ [ drop 1 ]ₜ) ∈ᵤ univ₀
    liftAcross = LiftSubst (one wf) g

    quoteAcross : Γ ◁ C ⊢ q [ drop 1 ]ₑ ≡ⱼ Quote (Tuple₁ (Var 0) [ drop 1 ]ₑ) ∷ Lift (Θ [ drop 1 ]ₜ)
    quoteAcross = QuoteSubst (one wf) (TmTuple₁ objVar) g

    spliceAcross : Γ ◁ C ⊢ Splice q [ drop 1 ]ₑ ≡ⱼ Splice (q [ drop 1 ]ₑ) ∷ Sig (Θ [ drop 1 ]ₜ)
    spliceAcross = SpliceSubst (one wf) input g

    -- The old object now has index one. The fresh level is still 2.
    readAcross : Γ ◁ C ⊢ Splice q [ drop 1 ]ₑ ∷ Sig (Θ [ drop 1 ]ₜ) ⇓ Tuple₁ (Var 1)
    readAcross = nbe (ECExt ctx runCode depth) (ESExt depth)
      (ETmSig₁ (ETmSubst (ESbDropₛ ESbId) ETmSig₀))
      (ETmSubst (ESbDropₛ ESbId) (ETmSplice (ETmQuote (ETmTuple₁ ETmVarᶻ)) ESplice))
      (RbTuple₁ ESingle (RbN₀ RbNVar))

    run : Γ ⊢ program ∷ R ⇓ Return q εᵣ
    run = let
        arg = ETmQuote (ETmTuple₁ ETmVarᶻ)
        proj = ETmFst (ETmSplice ETmVarᶻ ESplice) ESingle
        out = ETmRet (ETmQuote (ETmTuple₁ proj))
        next = EAppBeta (EClosure₁ (ETmSubst ESbId out))
        seq = ETmBindRet (ETmRet ETmVarᶻ) ETmLam next
      in nbe ctx depth (ETmFree runCode) (ETmApp ETmLam arg (EAppBeta (EClosure₁ seq)))
        (RbRet (RbQuote (RbTuple₁ ESingle (RbN₀ RbNVar))))

    produced : Γ ⊢ program ≡ⱼ Return q εᵣ ∷ R
    produced = correctness programTyped run

    -- Splice accepts a value. This is an inversion of a return in
    -- the metatheory, with no run operation in the calculus.
    returned : ∀ {v} → Γ ⊢ program ≡ⱼ Return v εᵣ ∷ R → Γ ⊢ v ∷ C ⇓ q
    returned eq with completeness eq
    ... | _ , (l , r′) , _ with nbeDet run l
    ... | refl with r′
    ... | nbe c d (ETmFree T) (ETmRet t) (RbRet rb) = nbe c d T t rb

    -- Whichever representative of the returned code we receive,
    -- splicing its only field recovers the initial object variable.
    consume : ∀ {v} → Γ ⊢ v ∷ C → Γ ⊢ program ≡ⱼ Return v εᵣ ∷ R →
      Δ ⊢ Lam object (Fst (Splice v)) ≡ⱼ Lam object (Var 0) ∷ P
    consume value eq = let
        sameCode = correctness value (returned eq)
        opened = TmEqTrans (SpliceCong (one wf) sameCode) beta
      in TmEqLam (TmEqTrans (TmEqFst₁ (tySig₀ wf) opened) (TmEqFst₁Beta objVar))

    roundTrip : Σ[ v ∈ Val ] (Γ ⊢ v ∷ C) × (Γ ⊢ program ≡ⱼ Return v εᵣ ∷ R) ×
      (Δ ⊢ Lam object (Fst (Splice v)) ≡ⱼ Lam object (Var 0) ∷ P)
    roundTrip = q , input , produced , consume input produced

-- The second field of a lifted telescope depends on the first.
-- Projecting through a neutral splice produces an open loop, even
-- though its two endpoints have exactly the same readback.
module DependentCode where
  O = Sig₀ {𝕠}
  B = Id O (Var 0) (Var 0)
  Θ = O ▷ B ▷ εₜ
  C = Lift Θ
  Γ = ε ◁ C
  Θ′ = Θ [ drop 1 ]ₜ
  r = Splice (Var 0)
  z = Fst r
  p = Fst (Snd r)
  D = B [ lift 𝕠 (drop 1) ]ₑ [ idₛ ◀ z ]ₑ

  tele : ε ⊢ₜ Θ ∈ᵤ univ₀
  tele = let
      d = tySig₀ {ι = 𝕠} CEmp
      x = TmTyConv (TmVarᶻ d) (tyEqSig₀Subst (display d))
      b = TmId (TmSig₀ (ctxExt d)) x x
    in TeleCons (TmSig₀ CEmp) (TeleCons b (TeleEmpty (ctxExt (tyRussel b))))

  code : ε ⊢ C
  code = tyRussel (LiftForm tele)

  g = display code
  tele′ = teleSubst tele g

  opened : Γ ⊢ r ∷ Sig Θ′
  opened = SpliceElim tele′ (TmTyConv (TmVarᶻ code) (tyEqRussel (LiftSubst tele g)))

  path : Γ ⊢ p ∷ D
  path = let
      d , b = sigmaTyInversion (tySig tele′)
      s = section d (TmFst d b opened)
      i = sig₁TyInversion b
      tail = TmTyConv (TmSnd d b opened) (tyEqSig₁Subst i s)
    in TmFst₁ (tySubst i s) tail

  vC = VLift (VSigma VSig₀ (⟨ Sig₁ B ⟩ []))
  n = NSplice (NVar 0)
  v = ↑ NFst n ∷ VSig₀
  I = VId VSig₀ v v
  loop = ↑ NFst (NSnd n) ∷ I
  ρ = [] ++ (↑ NVar 0 ∷ vC)

  ctx : ↑ Γ ⇝ ρ
  ctx = ECExt ECEmpty (ETmLift (ETmSigma ETmSig₀ _)) ESEmpty

  split : Split (↑ n ∷ VSigma VSig₀ (⟨ Sig₁ B ⟩ [])) v (↑ NSnd n ∷ VSig₁ I)
  split = EPairN (EClosure₁ (ETmSig₁ (ETmId ETmSig₀ ETmVarᶻ ETmVarᶻ)))

  runD : ⟦ D ⟧ ρ ⇝ I
  runD = let
      head = ETmFst (ETmSplice ETmVarᶻ ESpliceN) split
      arg = ESbExt ESbId head
      under = ESbExt (ESbComp (ESbDropₛ ESbId) (ESbDropₛ ESbId)) ETmVarᶻ
    in ETmSubst arg (ETmSubst under (ETmId ETmSig₀ ETmVarᶻ ETmVarᶻ))

  fiber : Γ ⊢ D ≡ⱼ Id O z z
  fiber = let head = RbN₀ (RbNFst (RbNSplice RbNVar))
    in correctnessTy (tmWfTy path) (nbeTy ctx (ESExt ESEmpty) runD (RbId RbSig₀ head head))

  runPath : ⟦ p ⟧ ρ ⇝ loop
  runPath = ETmFst (ETmSnd (ETmSplice ETmVarᶻ ESpliceN) split) ESingleN

  stuck : Γ ⊢ p ∷ D ⇓ p
  stuck = nbe ctx (ESExt ESEmpty) runD runPath (RbNId (RbNFst (RbNSnd (RbNSplice RbNVar))))

  sameEndpoints : Γ ⊢ Refl ∷ D
  sameEndpoints = let _ , x , _ = idTyInversion (proj₂ (tyEqWf fiber))
    in tmTyConv' (TmRefl x) fiber

  noPathEta : Γ ⊢ p ≡ⱼ Refl ∷ D → ⊥
  noPathEta eq with () ← same eq stuck (nbe ctx (ESExt ESEmpty) runD ETmRefl RbRefl)

  -- A constant motive suffices to distinguish J at this neutral
  -- loop from J at Refl. Both results have the empty record type.
  M = Lam object (Lam object O)
  result : Obj → Obj
  result q = M ∙[ object ] z ∙[ object ] q
  elim : Obj → Obj
  elim q = J O z z M Tuple₀ q

  endpoint : Γ ⊢ z ∷ O
  endpoint = let _ , x , _ = idTyInversion (proj₂ (tyEqWf fiber)) in x

  motive : Γ ⊢ M ∷ Motive O z univ₀
  motive = let family = tyPaths (TmSig₀ (ctxExt code)) endpoint
    in TmLam (TmLam (TmSig₀ (ctxExt (tyRussel family))))

  headEval : ⟦ z ⟧ ρ ⇝ v
  headEval = ETmFst (ETmSplice ETmVarᶻ ESpliceN) split

  target : ∀ {q w} → ⟦ q ⟧ ρ ⇝ w → ⟦ result q ⟧ ρ ⇝ VSig₀
  target run = ETmApp (ETmApp ETmLam headEval (EAppBeta (EClosure₁ ETmLam))) run
    (EAppBeta (EClosure₁ ETmSig₀))

  base : Γ ⊢ Tuple₀ ∷ result Refl
  base = let
      d = tyRussel (motiveResult (TmSig₀ (ctxExt code)) endpoint endpoint motive (TmRefl endpoint))
      eq = correctnessTy d (nbeTy ctx (ESExt ESEmpty) (target ETmRefl) RbSig₀)
    in tmTyConv' (TmTuple₀ (ctxExt code)) eq

  beta : Γ ⊢ elim Refl ≡ⱼ Tuple₀ ∷ result Refl
  beta = TmEqIdBeta (TmSig₀ (ctxExt code)) endpoint motive base

  induction : Γ ⊢ elim p ∷ result p
  induction = TmJ (TmSig₀ (ctxExt code)) endpoint endpoint motive base (TmTyConv path fiber)

  readJ : Γ ⊢ elim p ∷ result p ⇓ elim p
  readJ = let
      pathTy = ETmId ETmSig₀ headEval headEval
      run = ETmJN ETmLam ETmTuple₀ runPath pathTy (target ETmRefl) (target runPath)
      head = RbN₀ (RbNFst (RbNSplice RbNVar))
      readM = RbMotive (EAppBeta (EClosure₁ ETmLam)) (EAppBeta (EClosure₁ ETmSig₀)) RbSig₀
      readP = RbNFst (RbNSnd (RbNSplice RbNVar))
    in nbe ctx (ESExt ESEmpty) (target runPath) run
         (RbN₀ (RbNJ (RbId RbSig₀ head head) readM RbTuple₀ readP))

  baseAtTarget : Γ ⊢ Tuple₀ ∷ result p
  baseAtTarget = tmTyConv' (TmTuple₀ (ctxExt code))
    (correctnessTy (tmWfTy induction) (nbeTy ctx (ESExt ESEmpty) (target runPath) RbSig₀))

  noLoopReduction : Γ ⊢ elim p ≡ⱼ Tuple₀ ∷ result p → ⊥
  noLoopReduction eq with () ← same eq readJ (nbe ctx (ESExt ESEmpty) (target runPath) ETmTuple₀ RbTuple₀)

module HigherCode where
  Θ = Uo univ₀ ▷ εₜ
  C = Lift Θ
  r = Tuple₁ (Sig₀ {𝕠})

  tele : ε ⊢ₜ Θ ∈ᵤ lsuc univ₀
  tele = TeleCons (TmUniv CEmp) (TeleEmpty (ctxExt (tyUniv CEmp)))

  formation : ε ⊢ C ∷ Uv (lsuc univ₀)
  formation = LiftForm tele

  raised : ε ⊢ C ∷ Uv (lsuc (lsuc univ₀))
  raised = TmCum formation

  quoted : ε ⊢ Quote r ∷ C
  quoted = QuoteIntro {Θ = Θ} (TmTuple₁ (TmSig₀ CEmp))

  stagedType : ε ⊢ Fst (Splice (Quote r)) ∷ Uo univ₀
  stagedType = TmFst₁ (tyUniv CEmp) (SpliceElim tele quoted)

  readType : ε ⊢ Fst (Splice (Quote r)) ∷ Uo univ₀ ⇓ Sig₀
  readType = nbe ECEmpty ESEmpty ETmUniv
    (ETmFst (ETmSplice (ETmQuote (ETmTuple₁ ETmSig₀)) ESplice) ESingle) (RbTy RbSig₀)
