{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Examples.Computation where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.TwoLevel.Computation
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness using (completeness; completenessTy)
open import Otus.TwoLevel.Semantics.Soundness using (correctness; correctnessTy)

open Product
open PropositionalEq using (_≡_; ≡-trans)
open Empty

private
  variable
    Γ₁ Δ₁ : Context
    γ : Substitution
    X₁ Y₁ : Comp

  -- Any proposed equation forces these independently computed
  -- readbacks to coincide by completeness and determinism.
  same : ∀ {s} {a b A x y : Tm s} → Γ₁ ⊢ a ≡ⱼ b ∷ A →
    Γ₁ ⊢ a ∷ A ⇓ x → Γ₁ ⊢ b ∷ A ⇓ y → x ≡ y
  same eq l r with completeness eq
  ... | _ , (p , q) , _ = ≡-trans (nbeDet l p) (nbeDet q r)

  sameTy : ∀ {s} {A B C D : Tm s} → Γ₁ ⊢ A ≡ⱼ B →
    Γ₁ ⊢ A ⇓ᵗʸ C → Γ₁ ⊢ B ⇓ᵗʸ D → C ≡ D
  sameTy eq l r with completenessTy eq
  ... | _ , (p , q) , _ = ≡-trans (nbeTyDet l p) (nbeTyDet q r)

  uCong : Γ₁ ⊢ X₁ ≡ⱼ Y₁ → Γ₁ ⊢ U X₁ ≡ⱼ U Y₁
  uCong (tyEqJdg _ eq) = tyEqRussel (TmEqU eq)

  R = F Sig₀ εₜ

  resultType : ⊢ Γ₁ → Γ₁ ⊢ R
  resultType wf = tyFree (tySig₀ wf)

  resultSub : Γ₁ ⊢ γ ⇒ Δ₁ → Γ₁ ⊢ R [ γ ]ₑ ≡ⱼ R
  resultSub g = tyEqTrans (tyEqFreeSubst (tySig₀ (sbWfCodomain g)) g) (tyEqFree (tyEqSig₀Subst g))

  readR : ∀ {n} → ⌈ VFree 0 VSig₀ ⌉ᵗʸ n ≡ᵣ R
  readR = RbFree RbSig₀

  runR : ∀ {ρ} → ⟦ R ⟧ ρ ⇝ VFree 0 VSig₀
  runR = ETmFree ETmSig₀

-- A telescope returning two fields and one returning their tuple
-- have the same payload in the kernel. Arity remains observable at
-- every universe level and in arbitrary contexts.
arityInvariant : ∀ {Γ n m A B} → Γ ⊢ Free n A ≡ⱼ Free m B → n ≡ m
arityInvariant e with completenessTy e
... | _ , (nbeTy _ _ (ETmFree _) (RbFree _) , nbeTy _ _ (ETmFree _) (RbFree _)) , _ = PropositionalEq.refl

module HigherUniverse where
  param : ε ⊢ U (Uc univ₀) ∈ᵤ lsuc univ₀
  param = TmU (TmUniv CEmp)

  returnsType : ε ⊢ F (U (Uc univ₀)) εₜ ∈ᵤ lsuc univ₀
  returnsType = TmFree param

  inhabitant : ε ⊢ Return (Thunk R) εᵣ ∷ F (U (Uc univ₀)) εₜ
  inhabitant = TmRet (TmThunk (TmFree (TmSig₀ CEmp)))

  readType : ε ⊢ Return (Thunk R) εᵣ ∷ F (U (Uc univ₀)) εₜ ⇓ Return (Thunk R) εᵣ
  readType = nbe ECEmpty ESEmpty (ETmFree (ETmU ETmUniv)) (ETmRet (ETmThunk runR))
    (RbRet (RbThunk EForce (RbTy readR)))

  forceβ : ε ⊢ Force (Thunk R) ≡ⱼ R ∷ Uc univ₀
  forceβ = TmEqForceBeta (TmFree (TmSig₀ CEmp))

-- The second value has the type given by the first. Both the let
-- body and the curried function use both binders, in order.
module Dependent where
  A = Uv univ₀
  B = Var {𝕞} 0
  Θ = B ▷ εₜ
  T = A ▷ Θ
  S = Sig T
  M = F A Θ
  xs = (Sig₀ {𝕞}) ▹ Tuple₀ ▹ εᵣ
  args = idₛ ◀ᵣ xs
  t = Return Sig₀ (Tuple₀ ▹ εᵣ)
  h = Return (Var 1) (Var 0 ▹ εᵣ)

  tele : ∀ {Γ} → ⊢ Γ → Γ ⊢ₜ T ∈ᵤ lsuc univ₀
  tele wf = let
      D = tyUniv {s = val} {u = univ₀} wf
      V = TmTyConv (TmVarᶻ D) (tyEqUSubst (display D))
    in TeleCons (TmUniv wf) (TeleCons (TmCum V) (TeleEmpty (ctxExt (tyRussel V))))

  ⊢T : ε ⊢ₜ T ∈ᵤ lsuc univ₀
  ⊢T = tele CEmp

  values : ε ⊢ᵣ xs ∷ T
  values = let
      D = tyUniv {s = val} {u = univ₀} CEmp
      a = TmSig₀ CEmp
      sec = section D a
      V = tyRussel (TmTyConv (TmVarᶻ D) (tyEqUSubst (display D)))
      substV = correctnessTy (tySubst V sec)
        (nbeTy ECEmpty ESEmpty (ETmSubst (ESbExt ESbId ETmSig₀) ETmVarᶻ) RbSig₀)
    in recAt ⊢T (cons (tmTyConv' a (tyEqSubstId D))
                      (cons (tmTyConv' (TmTuple₀ CEmp) substV) (nil CEmp)))

  producer : ε ⊢ t ∷ M
  producer = TmReturn values

  single : ε ⊢ Return (Tuple xs) εᵣ ∷ F S εₜ
  single = TmRet (TmTuple values)

  -- Both protocols use exactly the same payload. Readback retains
  -- the number of results, even under conversion at a larger level.
  readS : ∀ {ρ n} → ⌈ VSigma (VUniv univ₀) (⟨ Sig₁ B ⟩ ρ) ⌉ᵗʸ n ≡ᵣ S
  readS {n = n} = let
      zeroIndex = PropositionalEq.cong Var (m+n∸n≡m 0 n)
    in RbSigma RbUniv (EClosure₁ (ETmSig₁ ETmVarᶻ)) (RbSig₁ (RbNTy (quoteNeConv zeroIndex RbNVar)))

  readTwo : ε ⊢ M ⇓ᵗʸ M
  readTwo = nbeTy ECEmpty ESEmpty (ETmFree (ETmSigma ETmUniv _)) (RbFree readS)

  readOne : ε ⊢ F S εₜ ⇓ᵗʸ F S εₜ
  readOne = nbeTy ECEmpty ESEmpty (ETmFree (ETmSigma ETmUniv _)) (RbFree readS)

  twoAreNotOne : ε ⊢ M ≡ⱼ F S εₜ → ⊥
  twoAreNotOne eq with () ← sameTy eq readTwo readOne

  anyTwoAreNotOne : ∀ {Γ A B C} → Γ ⊢ F A (B ▷ εₜ) ≡ⱼ F C εₜ → ⊥
  anyTwoAreNotOne eq with () ← arityInvariant eq

  Δ = ε ◁ₜ T
  ρ = [] ++ (↑ NVar {𝕞} 0 ∷ VUniv univ₀) ++ (↑ NVar {𝕞} 1 ∷ (↑ NVar {𝕞} 0 ∷ VUniv univ₀))

  ↑Δ : ↑ Δ ⇝ ρ
  ↑Δ = ECExt (ECExt ECEmpty ETmUniv ESEmpty) ETmVarᶻ (ESExt ESEmpty)

  wf : ⊢ Δ
  wf = ctxTele ⊢T

  -- This works in an arbitrary base context, including one that
  -- already contains a suspended producer.
  variables : ∀ {Ξ} → ⊢ Ξ → Ξ ◁ₜ T ⊢ᵣ (Var 1 ▹ Var 0 ▹ εᵣ) ∷ T
  variables ctx = let
      D = tyUniv {s = val} {u = univ₀} ctx
      V = TmTyConv (TmVarᶻ D) (tyEqUSubst (display D))
      d = display (tyRussel V)
      first = TmTyConv (TmVarˢ V (tyRussel V)) (tyEqUSubst d)
      D′ = tyUniv {s = val} {u = univ₀} (sbWfCtx d)
      sec = section D′ first
      left = TmEqSubstVarDrop (TmVarᶻ D) d
      right = TmEqSubstVarExt (TmVarᶻ D′) sec
      c = tyEqTrans (tyEqSubst₁ (tyEqUSubst (display D)) d) (tyEqUSubst d)
      c′ = tyEqTrans (tyEqSubst₁ (tyEqUSubst (display D′)) sec) (tyEqUSubst sec)
      eq = TmEqTrans (TmEqConv left c) (TmEqSym (TmEqConv right c′))
      second = TmTyConv (TmVarᶻ (tyRussel V)) (tyEqRussel eq)
    in recAt (tele (sbWfCtx d)) (cons (tmTyConv' first (tyEqSubstId D′)) (cons second (nil (sbWfCtx d))))

  openValues : Δ ⊢ᵣ (Var 1 ▹ Var 0 ▹ εᵣ) ∷ T
  openValues = variables CEmp

  ⊢M : ε ⊢ M
  ⊢M = tyRussel (TmF ⊢T)

  ⊢h : Δ ⊢ h ∷ M [ drop 2 ]ₑ
  ⊢h = let
      D = tyUniv {s = val} {u = univ₀} CEmp
      V = TmTyConv (TmVarᶻ D) (tyEqUSubst (display D))
      d = SbDropˢ (display D) (tyRussel V)
      run = ETmSubst (ESbDropₛ (ESbDropₛ ESbId)) (ETmFree (ETmSigma ETmUniv _))
      conv = correctnessTy (tySubst ⊢M d) (nbeTy ↑Δ (ESExt (ESExt ESEmpty)) run (RbFree readS))
    in tmTyConv' (TmReturn openValues) conv

  letβ : ε ⊢ Let A Θ M t h ≡ⱼ h [ args ]ₑ ∷ M
  letβ = LetBeta values ⊢M ⊢h

  reduction : ε ⊢ h [ args ]ₑ ∷ M
  reduction = LetReduct values ⊢M ⊢h

  readBody : ε ⊢ h [ args ]ₑ ∷ M ⇓ t
  readBody = let
      sec = ESbExt (ESbExt ESbId ETmSig₀) ETmTuple₀
      run = ETmRet (ETmPair (ETmVarˢ ETmVarᶻ _) (ETmTuple₁ ETmVarᶻ))
      rb = RbRet (RbPair EPair (EClosure₁ (ETmSig₁ ETmVarᶻ))
                  (RbTy RbSig₀) (RbTuple₁ ESingle RbTuple₀))
    in nbe ECEmpty ESEmpty (ETmFree (ETmSigma ETmUniv _)) (ETmSubst sec run) rb

  readLet : ε ⊢ Let A Θ M t h ∷ M ⇓ t
  readLet = let
      pair = ETmPair ETmSig₀ (ETmTuple₁ ETmTuple₀)
      first = ETmFst ETmVarᶻ EPair
      second = ETmFst (ETmSnd ETmVarᶻ EPair) ESingle
      spread′ = ESbExt (ESbExt (ESbDropₛ ESbId) first) second
      ret = ETmRet (ETmPair (ETmVarˢ ETmVarᶻ _) (ETmTuple₁ ETmVarᶻ))
      app = EAppBeta (EClosure₁ (ETmSubst spread′ ret))
      rb = RbRet (RbPair EPair (EClosure₁ (ETmSig₁ ETmVarᶻ))
                  (RbTy RbSig₀) (RbTuple₁ ESingle RbTuple₀))
    in nbe ECEmpty ESEmpty (ETmFree (ETmSigma ETmUniv _)) (ETmBindRet (ETmRet pair) ETmLam app) rb

  curried : ε ⊢ CLam Θ h ∷ CompPi A Θ M
  curried = TmCLam ⊢T (TmReturn openValues)

  curriedβ : ε ⊢ CApp (CLam Θ h) Sig₀ (Tuple₀ ▹ εᵣ) ≡ⱼ h [ args ]ₑ ∷ M [ args ]ₑ
  curriedβ = CompPiBeta (TmReturn openValues) values

  curriedη : ε ⊢ CLam Θ h ≡ⱼ CExpand A Θ (CLam Θ h) ∷ CompPi A Θ M
  curriedη = CompPiEta ⊢T (tmWfTy (TmReturn openValues)) curried

-- Every example below has typed terms on both sides. We refute
-- each equation by reading back its two distinct neutral spines.
module Sequencing where
  Γ = ε ◁ U R
  Δ = Γ ◁ (Sig₀ {𝕞})
  t = Force (Var 0)
  u = t [ drop 1 ]ₑ
  w = Return (Var 0) εᵣ
  w′ = w [ lift 𝕞 (drop 1) ]ₑ

  L : Comp → Comp → Comp
  L = Let Sig₀ εₜ R

  wf : ⊢ Γ
  wf = ctxExt (tyU (resultType CEmp))

  d : Δ ⊢ drop 1 ⇒ Γ
  d = display (tySig₀ wf)

  ⊢a : Γ ⊢ Var 0 ∷ U R
  ⊢a = let
      X = resultType CEmp
      g = display (tyU X)
    in TmTyConv (TmVarᶻ (tyU X)) (tyEqTrans (tyEqUSuspend X g) (uCong (resultSub g)))

  ⊢t : Γ ⊢ t ∷ R
  ⊢t = TmForce (resultType wf) ⊢a

  ⊢u : Δ ⊢ u ∷ R
  ⊢u = TmTyConv (TmSubst ⊢t d) (resultSub d)

  ⊢w : Δ ⊢ w ∷ R
  ⊢w = TmRet (TmTyConv (TmVarᶻ (tySig₀ wf)) (tyEqSig₀Subst d))

  ⊢w′ : Δ ◁ (Sig₀ {𝕞}) ⊢ w′ ∷ R
  ⊢w′ = let
      D = tySig₀ (sbWfCtx d)
      base = SbComp d (display D)
      x = TmTyConv (TmVarᶻ D) (tyEqSig₀Subst (display D))
      l = SbExt base (tySig₀ wf) (tmTyConv' x (tyEqSig₀Subst base))
    in TmTyConv (TmSubst ⊢w l) (resultSub l)

  seq : ∀ {Ξ f b} → Ξ ⊢ f ∷ R → Ξ ◁ (Sig₀ {𝕞}) ⊢ b ∷ R → Ξ ⊢ L f b ∷ R
  seq f b = let
      ctx = tmWfCtx f
      D = tySig₀ ctx
      tel = TeleCons (TmSig₀ ctx) (TeleEmpty (ctxExt D))
    in TmLet tel f (resultType ctx) (tmTyConv' b (resultSub (display D)))

  rewrap : Γ ⊢ L t w ∷ R
  rewrap = seq ⊢t ⊢w

  leftNested : Γ ⊢ L (L t u) w ∷ R
  leftNested = seq (seq ⊢t ⊢u) ⊢w

  rightNested : Γ ⊢ L t (L u w′) ∷ R
  rightNested = seq ⊢t (seq ⊢u ⊢w′)

  ρ = [] ++ (↑ NVar {𝕞} 0 ∷ VU (VFree 0 (VSig₀ {𝕞})))
  ↑Γ : ↑ Γ ⇝ ρ
  ↑Γ = ECExt ECEmpty (ETmU runR) ESEmpty

  uη : Γ ⊢ Var 0 ≡ⱼ Thunk t ∷ U R
  uη = TmEqUEta (resultType wf) ⊢a

  readThunk : Γ ⊢ Var 0 ∷ U R ⇓ Thunk t
  readThunk = nbe ↑Γ (ESExt ESEmpty) (ETmU runR) ETmVarᶻ
    (RbThunk EForceN (RbNFree (RbNForce RbNVar)))

  readT : Γ ⊢ t ∷ R ⇓ t
  readT = nbe ↑Γ (ESExt ESEmpty) runR (ETmForce ETmVarᶻ EForceN) (RbNFree (RbNForce RbNVar))

  -- A fresh return binder at empty tuple type remains a variable.
  readRewrap : Γ ⊢ L t w ∷ R ⇓ Bind 0 Sig₀ R t (Lam computation w)
  readRewrap = let
      run = ETmBindN (ETmForce ETmVarᶻ EForceN) ETmSig₀ runR ETmLam
      act = EAppBeta (EClosure₁ (ETmSubst ESbId (ETmRet ETmVarᶻ)))
      rb = RbNLet RbSig₀ readR (RbNForce RbNVar) act (RbRet (RbN₀ RbNVar))
    in nbe ↑Γ (ESExt ESEmpty) runR run (RbNFree rb)

  noFEta : Γ ⊢ L t w ≡ⱼ t ∷ R → ⊥
  noFEta eq with () ← same eq readRewrap readT

  -- In the left nesting both lets lie on the outer spine. On the
  -- right the second let occurs inside the first continuation.
  readLeft : Γ ⊢ L (L t u) w ∷ R ⇓
    Bind 0 Sig₀ R (Bind 0 Sig₀ R t (Lam computation (Force (Var 1)))) (Lam computation w)
  readLeft = let
      first = ETmBindN (ETmForce ETmVarᶻ EForceN) ETmSig₀ runR ETmLam
      run = ETmBindN first ETmSig₀ runR ETmLam
      skip = ETmSubst (ESbDropₛ ESbId) (ETmForce ETmVarᶻ EForceN)
      a = EAppBeta (EClosure₁ (ETmSubst ESbId skip))
      b = EAppBeta (EClosure₁ (ETmSubst ESbId (ETmRet ETmVarᶻ)))
      inner = RbNLet RbSig₀ readR (RbNForce RbNVar) a (RbNFree (RbNForce RbNVar))
      outer = RbNLet RbSig₀ readR inner b (RbRet (RbN₀ RbNVar))
    in nbe ↑Γ (ESExt ESEmpty) runR run (RbNFree outer)

  readRight : Γ ⊢ L t (L u w′) ∷ R ⇓
    Bind 0 Sig₀ R t (Lam computation (Bind 0 Sig₀ R (Force (Var 1)) (Lam computation w)))
  readRight = let
      run = ETmBindN (ETmForce ETmVarᶻ EForceN) ETmSig₀ runR ETmLam
      skip = ETmSubst (ESbDropₛ ESbId) (ETmForce ETmVarᶻ EForceN)
      inner = ETmBindN skip ETmSig₀ runR ETmLam
      a = EAppBeta (EClosure₁ (ETmSubst ESbId inner))
      l = ESbExt (ESbComp (ESbDropₛ ESbId) (ESbDropₛ ESbId)) ETmVarᶻ
      b = EAppBeta (EClosure₁ (ETmSubst ESbId (ETmSubst l (ETmRet ETmVarᶻ))))
      inside = RbNLet RbSig₀ readR (RbNForce RbNVar) b (RbRet (RbN₀ RbNVar))
      outside = RbNLet RbSig₀ readR (RbNForce RbNVar) a (RbNFree inside)
    in nbe ↑Γ (ESExt ESEmpty) runR run (RbNFree outside)

  noAssociativity : Γ ⊢ L (L t u) w ≡ⱼ L t (L u w′) ∷ R → ⊥
  noAssociativity eq with () ← same eq readLeft readRight

-- T6. A producer returns one suspended function. Forcing it in the
-- body gives a neutral at Pi. Readback must η-expand that neutral
-- even when the entire let is immediately applied at result type R.
module UnderApplication where
  Y = Pi computation Sig₀ R
  A = U Y
  P = F A εₜ
  Γ = ε ◁ U P
  Δ = Γ ◁ A
  t = Force (Var 0)
  h = Force (Var 0)
  fn = Let A εₜ Y t h
  outside = fn ∙[ computation ] Tuple₀
  inside = Let A εₜ R t (h ∙[ computation ] (Tuple₀ [ drop 1 ]ₑ))

  function : ∀ {Ξ} → ⊢ Ξ → Ξ ⊢ Y ∈ᵤ univ₀
  function wf = TmPi (TmSig₀ wf) (TmFree (TmSig₀ (ctxExt (tySig₀ wf))))

  funSub : ∀ {Ξ Φ σ} → Ξ ⊢ σ ⇒ Φ → Ξ ⊢ Y [ σ ]ₑ ≡ⱼ Y
  funSub g = let
      D = tySig₀ (sbWfCodomain g)
      view = tyEqPiSubst (tyRussel (function (sbWfCodomain g))) g
    in tyEqTrans view (tyEqPi (tySubst D g) (tyEqSig₀Subst g) (resultSub (liftSb g D)))

  ⊢P : ∀ {Ξ} → ⊢ Ξ → Ξ ⊢ P
  ⊢P ctx = tyFree (tyU (tyRussel (function ctx)))

  wf : ⊢ Γ
  wf = ctxExt (tyU (⊢P CEmp))

  D : Γ ⊢ A
  D = tyU (tyRussel (function wf))

  d : Δ ⊢ drop 1 ⇒ Γ
  d = display D

  tel : Γ ⊢ₜ (A ▷ εₜ) ∈ᵤ univ₀
  tel = TeleCons (TmU (function wf)) (TeleEmpty (ctxExt D))

  ⊢t : Γ ⊢ t ∷ P
  ⊢t = let
      g = display (tyU (⊢P CEmp))
      Y₀ = tyRussel (function CEmp)
      a = tyEqTrans (tyEqUSuspend Y₀ g) (uCong (funSub g))
      p = tyEqTrans (tyEqFreeSubst (tyU Y₀) g) (tyEqFree a)
      view = tyEqTrans (tyEqUSuspend (⊢P CEmp) g) (uCong p)
    in TmForce (⊢P wf) (TmTyConv (TmVarᶻ (tyU (⊢P CEmp))) view)

  ⊢h : Δ ⊢ h ∷ Y [ drop 1 ]ₑ
  ⊢h = let Y′ = tyRussel (function wf)
    in TmForce (tySubst Y′ d) (TmTyConv (TmVarᶻ D) (tyEqUSuspend Y′ d))

  ⊢fn : Γ ⊢ fn ∷ Y
  ⊢fn = TmLet tel ⊢t (tyRussel (function wf)) ⊢h

  ⊢outside : Γ ⊢ outside ∷ R
  ⊢outside = TmTyConv (TmApp ⊢fn (TmTuple₀ wf)) (resultSub (section (tySig₀ wf) (TmTuple₀ wf)))

  ⊢inside : Γ ⊢ inside ∷ R
  ⊢inside = let
      b = TmTyConv (TmSubst (TmTuple₀ wf) d) (tyEqSig₀Subst d)
      app = TmApp (TmTyConv ⊢h (funSub d)) b
      c = resultSub (section (tySig₀ (ctxExt D)) b)
    in TmLet tel ⊢t (resultType wf) (tmTyConv' (TmTyConv app c) (resultSub d))

  VY : Env → Computation
  VY ρ = VPi computation VSig₀ (⟨ R ⟩ ρ)

  ρ = [] ++ (↑ NVar {𝕞} 0 ∷ VU (VFree 0 (VU (VY []))))

  runY : ∀ {θ} → ⟦ Y ⟧ θ ⇝ VY θ
  runY = ETmPi ETmSig₀ R

  readY : ∀ {θ n} → ⌈ VY θ ⌉ᵗʸ n ≡ᵣ Y
  readY = RbPi RbSig₀ (EClosure₁ runR) readR

  ↑Γ : ↑ Γ ⇝ ρ
  ↑Γ = ECExt ECEmpty (ETmU (ETmFree (ETmU runY))) ESEmpty

  -- The inner lambda is introduced solely by readback. The original
  -- body h has no lambda. Its variable moves under the new binder.
  expanded = Lam computation ((Force (Var 1)) ∙[ computation ] Var 0)
  frame = Bind 0 A Y t (Lam computation expanded)

  readOutside : Γ ⊢ outside ∷ R ⇓ frame ∙[ computation ] Tuple₀
  readOutside = let
      force = ETmForce ETmVarᶻ EForceN
      stuck = ETmBindN force (ETmU runY) runY ETmLam
      run = ETmApp stuck ETmTuple₀ (EAppN (EClosure₁ runR))
      act = EAppBeta (EClosure₁ (ETmSubst ESbId (ETmForce ETmVarᶻ EForceN)))
      body = RbNFree (RbNApp (RbNForce RbNVar) (RbN₀ RbNVar))
      eta = RbLam (EAppN (EClosure₁ runR)) (EClosure₁ runR) body
      rb = RbNLet (RbU readY) readY (RbNForce RbNVar) act eta
    in nbe ↑Γ (ESExt ESEmpty) runR run (RbNFree (RbNApp rb RbTuple₀))

  readInside : Γ ⊢ inside ∷ R ⇓ Bind 0 A R t (Lam computation (h ∙[ computation ] Tuple₀))
  readInside = let
      run = ETmBindN (ETmForce ETmVarᶻ EForceN) (ETmU runY) runR ETmLam
      arg = ETmSubst (ESbDropₛ ESbId) ETmTuple₀
      app = ETmApp (ETmForce ETmVarᶻ EForceN) arg (EAppN (EClosure₁ runR))
      act = EAppBeta (EClosure₁ (ETmSubst ESbId app))
      body = RbNFree (RbNApp (RbNForce RbNVar) RbTuple₀)
      rb = RbNLet (RbU readY) readR (RbNForce RbNVar) act body
    in nbe ↑Γ (ESExt ESEmpty) runR run (RbNFree rb)

  readFunction : Γ ⊢ fn ∷ Y ⇓ Lam computation ((Bind 0 A Y (Force (Var 1)) (Lam computation expanded)) ∙[ computation ] Var 0)
  readFunction = let
      run = ETmBindN (ETmForce ETmVarᶻ EForceN) (ETmU runY) runY ETmLam
      act = EAppBeta (EClosure₁ (ETmSubst ESbId (ETmForce ETmVarᶻ EForceN)))
      body = RbNFree (RbNApp (RbNForce RbNVar) (RbN₀ RbNVar))
      eta = RbLam (EAppN (EClosure₁ runR)) (EClosure₁ runR) body
      rb = RbNLet (RbU readY) readY (RbNForce RbNVar) act eta
      outer = RbNFree (RbNApp rb (RbN₀ RbNVar))
    in nbe ↑Γ (ESExt ESEmpty) runY run (RbLam (EAppN (EClosure₁ runR)) (EClosure₁ runR) outer)

  correctOutside : Γ ⊢ outside ≡ⱼ frame ∙[ computation ] Tuple₀ ∷ R
  correctOutside = correctness ⊢outside readOutside

  noCommutingConversion : Γ ⊢ outside ≡ⱼ inside ∷ R → ⊥
  noCommutingConversion eq with () ← same eq readOutside readInside

-- The same failure of F-η persists with a dependent second binder.
-- The let reads back both projections. In particular neither field
-- becomes a new computation variable.
module OpenResults where
  open Dependent using (A; B; Θ; T; S; M; h; tele; variables; readS; ⊢M)

  Γ = ε ◁ U M
  Δ = Γ ◁ₜ T
  t = Force (Var 0)
  term = Let A Θ M t h
  args = Return (Fst (Var 0)) (Fst (Snd (Var 0)) ▹ εᵣ)

  V : Env → Value
  V θ = VSigma (VUniv univ₀) (⟨ Sig₁ B ⟩ θ)

  ρ = [] ++ (↑ NVar {𝕞} 0 ∷ VU (VFree 1 (V [])))
  ↑Γ : ↑ Γ ⇝ ρ
  ↑Γ = ECExt ECEmpty (ETmU (ETmFree (ETmSigma ETmUniv _))) ESEmpty

  wf : ⊢ Γ
  wf = ctxExt (tyU ⊢M)

  ⊢t : Γ ⊢ t ∷ M
  ⊢t = let
      a = TmVarᶻ (tyU ⊢M)
      run = ETmSubst (ESbDropₛ ESbId) (ETmU (ETmFree (ETmSigma ETmUniv _)))
      eq = correctnessTy (tmWfTy a) (nbeTy ↑Γ (ESExt ESEmpty) run (RbU (RbFree readS)))
    in TmForce (tyRussel (TmF (tele wf))) (TmTyConv a eq)

  ⊢term : Γ ⊢ term ∷ M
  ⊢term = let
      D = tyUniv {s = val} {u = univ₀} wf
      x = TmTyConv (TmVarᶻ D) (tyEqUSubst (display D))
      d = SbDropˢ (display D) (tyRussel x)
      Y = tyRussel (TmF (tele wf))
      ↑Δ = ECExt (ECExt ↑Γ ETmUniv (ESExt ESEmpty)) ETmVarᶻ (ESExt (ESExt ESEmpty))
      depth = ESExt (ESExt (ESExt ESEmpty))
      run = ETmSubst (ESbDropₛ (ESbDropₛ ESbId)) (ETmFree (ETmSigma ETmUniv _))
      conv = correctnessTy (tySubst Y d) (nbeTy ↑Δ depth run (RbFree readS))
    in TmLet (tele wf) ⊢t Y (tmTyConv' (TmReturn (variables wf)) conv)

  readForce : Γ ⊢ t ∷ M ⇓ t
  readForce = nbe ↑Γ (ESExt ESEmpty) (ETmFree (ETmSigma ETmUniv _)) (ETmForce ETmVarᶻ EForceN)
    (RbNFree (RbNForce RbNVar))

  readLet : Γ ⊢ term ∷ M ⇓ Bind 1 S M t (Lam computation args)
  readLet = let
      run = ETmBindN (ETmForce ETmVarᶻ EForceN) (ETmSigma ETmUniv _) (ETmFree (ETmSigma ETmUniv _)) ETmLam
      first = ETmFst ETmVarᶻ (EPairN (EClosure₁ (ETmSig₁ ETmVarᶻ)))
      second = ETmFst (ETmSnd ETmVarᶻ (EPairN (EClosure₁ (ETmSig₁ ETmVarᶻ)))) ESingleN
      spread′ = ESbExt (ESbExt (ESbDropₛ ESbId) first) second
      ret = ETmRet (ETmPair (ETmVarˢ ETmVarᶻ _) (ETmTuple₁ ETmVarᶻ))
      act = EAppBeta (EClosure₁ (ETmSubst spread′ ret))
      a = RbTy (RbNTy (RbNFst RbNVar))
      b = RbTuple₁ ESingle (RbNe (RbNFst (RbNSnd RbNVar)))
      body = RbRet (RbPair EPair (EClosure₁ (ETmSig₁ ETmVarᶻ)) a b)
      rb = RbNLet readS (RbFree readS) (RbNForce RbNVar) act body
    in nbe ↑Γ (ESExt ESEmpty) (ETmFree (ETmSigma ETmUniv _)) run (RbNFree rb)

  noFEta : Γ ⊢ term ≡ⱼ t ∷ M → ⊥
  noFEta eq with () ← same eq readLet readForce

-- T3. An empty suffix is canonical even when the final field has
-- empty tuple type and must stay neutral.
module LastField where
  S = Sig₁ (Sig₀ {𝕞})
  Γ = ε ◁ S
  r = Var {𝕞} 0

  ⊢r : Γ ⊢ r ∷ S
  ⊢r = let
      D = tySig₀ CEmp
      d = display (tySig₁ D)
      e = tyEqTrans (tyEqSig₁Subst D d) (tyEqRussel (TmEqSig₁ (TmEqSig₀Subst d)))
    in TmTyConv (TmVarᶻ (tySig₁ D)) e

  eta : Γ ⊢ r ≡ⱼ Tuple₁ (Proj r 0) ∷ S
  eta = SigEta {A = Sig₀} {Θ = εₜ} ⊢r

  suffix : Γ ⊢ Tail r 0 ≡ⱼ Tuple₀ ∷ Sig₀
  suffix = TailLast {Θ = Sig₀ ▷ εₜ} ⊢r suffixHere

  ⊢field : Γ ⊢ Proj r 0 ∷ Sig₀
  ⊢field = TmFst₁ (tySig₀ (tmWfCtx ⊢r)) ⊢r

  ↑Γ : ↑ Γ ⇝ [] ++ (↑ NVar 0 ∷ VSig₁ (VSig₀ {𝕞}))
  ↑Γ = ECExt ECEmpty (ETmSig₁ ETmSig₀) ESEmpty

  readTuple : Γ ⊢ r ∷ S ⇓ Tuple₁ (Proj r 0)
  readTuple = nbe ↑Γ (ESExt ESEmpty) (ETmSig₁ ETmSig₀) ETmVarᶻ (RbTuple₁ ESingleN (RbN₀ (RbNFst RbNVar)))

  readField : Γ ⊢ Proj r 0 ∷ Sig₀ ⇓ Proj r 0
  readField = nbe ↑Γ (ESExt ESEmpty) ETmSig₀ (ETmFst ETmVarᶻ ESingleN) (RbN₀ (RbNFst RbNVar))

  readSuffix : Γ ⊢ Tail r 0 ∷ Sig₀ ⇓ Tuple₀
  readSuffix = nbe ↑Γ (ESExt ESEmpty) ETmSig₀ (ETmSnd ETmVarᶻ ESingleN) RbTuple₀

  noEmptyEta : Γ ⊢ Proj r 0 ≡ⱼ Tuple₀ ∷ Sig₀ → ⊥
  noEmptyEta e with () ← same e readField (nbe ↑Γ (ESExt ESEmpty) ETmSig₀ ETmTuple₀ RbTuple₀)

  fieldIsNotTail : Γ ⊢ Proj r 0 ≡ⱼ Tail r 0 ∷ Sig₀ → ⊥
  fieldIsNotTail e with () ← same e readField readSuffix
