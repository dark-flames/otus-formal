{-# OPTIONS --without-K --safe #-}
module Otus.Examples.Identity where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Semantics hiding (ctxExt)

open Product
open PropositionalEq using (_≡_)

-- The carrier is recoverable from an equality of identity types
-- even when the same raw endpoints check at several types.
idCarrier : ∀ {Γ A B a b c d} → Γ ⊢ Id A a b ≡ⱼ Id B c d → Γ ⊢ A ≡ⱼ B
idCarrier eq with completenessTy eq
... | _ , (nbeTy ctx i (ETmId A _ _) (RbId l _ _) , nbeTy ctx′ j (ETmId B _ _) (RbId r _ _)) , _ = let
    p , q = tyEqWf eq
    left = correctnessTy (proj₁ (idTyInversion p)) (nbeTy ctx i A l)
    right = correctnessTy (proj₁ (idTyInversion q)) (nbeTy ctx′ j B r)
  in tyEqTrans left (tyEqSym right)

-- A path between functions on singleton records cannot be converted
-- to a path between functions on pairs. This test needs no slice.
module StaticCarrier where
  open Empty

  D = Sig₁ (Sig₀ {𝕠})
  E = Sig (Sig₀ {𝕠} ▷ Univ univ₀ ▷ εₜ)

  H : Obj → Obj
  H T = Pi object T (Pi object T (Univ (lsuc univ₀)))

  different : ∀ {Γ} → Γ ⊢ H D ≡ⱼ H E → ⊥
  different eq with completenessTy eq
  ... | _ , (nbeTy _ _ (ETmPi (ETmSig₁ _) _) (RbPi (RbSig₁ _) _ _) ,
             nbeTy _ _ (ETmPi (ETmSigma _ _) _) (RbPi () _ _)) , _

  separate : ∀ {Γ f g h k} → Γ ⊢ Id (H D) f g ≡ⱼ Id (H E) h k → ⊥
  separate eq = different (idCarrier eq)

-- The same function occurs once as a variable and once η-expanded.
-- The carrier determines how to read both endpoints.
module FunctionEndpoints where
  F = Pi object Nat Nat
  Γ = ε ◁ F
  f = Var {𝕠} 0
  fη = Lam object (Var 1 ∙[ object ] Var 0)
  expanded = Lam object ((f [ drop 1 ]ₑ) ∙[ object ] Var 0)

  ⊢F : ε ⊢ F
  ⊢F = tyPi (tyNat CEmp) (tyNat (ctxExt (tyNat CEmp)))

  Γ⊢F : Γ ⊢ F ∈ᵤ univ₀
  Γ⊢F = TmPi (TmNat (ctxExt ⊢F)) (TmNat (ctxExt (tyNat (ctxExt ⊢F))))

  Γ⊢f : Γ ⊢ f ∷ F
  Γ⊢f = let
      g = display ⊢F
      step = tyEqPiSubst ⊢F g
      reduce = tyEqPi (tySubst (tyNat CEmp) g) (tyEqNatSubst g)
                       (tyEqNatSubst (liftSb g (tyNat CEmp)))
    in TmTyConv (TmVarᶻ ⊢F) (tyEqTrans step reduce)

  ⊢endpoints : Γ ⊢ Id F f expanded
  ⊢endpoints = tyRussel (TmId Γ⊢F Γ⊢f (proj₂ (tmEqWf (TmEqPiEta Γ⊢f))))

  endpoints⇓ : Γ ⊢ Id F f expanded ⇓ᵗʸ Id F fη fη
  endpoints⇓ = let
      runF = ETmPi ETmNat Nat
      ↑Γ = ECExt ECEmpty runF ESEmpty
      f∙x = EAppN (EClosure₁ ETmNat)
      app = ETmApp (ETmSubst (ESbDropₛ ESbId) ETmVarᶻ) ETmVarᶻ f∙x
      read = RbNNat (RbNApp RbNVar (RbNNat RbNVar))
      left = RbLam f∙x (EClosure₁ ETmNat) read
      right = RbLam (EAppBeta (EClosure₁ app)) (EClosure₁ ETmNat) read
    in nbeTy ↑Γ (ESExt ESEmpty) (ETmId (ETmPi ETmNat Nat) ETmVarᶻ ETmLam)
         (RbId (RbPi RbNat (EClosure₁ ETmNat) RbNat) left right)

  unique : proj₁ (normalizationTy ⊢endpoints) ≡ Id F fη fη
  unique = proj₂ (proj₂ (normalizationTy ⊢endpoints)) endpoints⇓

  reflAtη : Γ ⊢ Refl ∷ Id F f expanded
  reflAtη = TmTyConv (TmRefl Γ⊢f)
    (tyEqRussel (TmEqId (tmEqRefl Γ⊢F) (tmEqRefl Γ⊢f) (TmEqPiEta Γ⊢f)))

-- The carrier lives in U₀. The motive returns U₀, so it lives one
-- universe higher. The base itself still has a substitution to compute.
module LargeElimination where
  P = Lam object (Lam object (Univ univ₀))
  d = Nat [ idₛ ]ₑ
  C = P ∙[ object ] Zero ∙[ object ] Refl
  j = J Nat Zero Zero P d Refl

  ⊢P : ε ⊢ P ∷ Motive Nat Zero (lsuc univ₀)
  ⊢P = let I = tyRussel (tyPaths (TmNat CEmp) (TmZero CEmp))
    in TmLam (TmLam (TmUniv (ctxExt I)))

  runC : ⟦ C ⟧ [] ⇝ VUniv univ₀
  runC = ETmApp (ETmApp ETmLam ETmZero (EAppBeta (EClosure₁ ETmLam)))
                ETmRefl (EAppBeta (EClosure₁ ETmUniv))

  ⊢d : ε ⊢ d ∷ C
  ⊢d = let
      zero₀ = TmZero CEmp
      ⊢C = tyRussel (motiveResult (TmNat CEmp) zero₀ zero₀ ⊢P (TmRefl zero₀))
      C≡U = correctnessTy ⊢C (nbeTy ECEmpty ESEmpty runC RbUniv)
      id = SbId CEmp
    in tmTyConv' (TmTyConv (TmSubst (TmNat CEmp) id) (tyEqUSubst id)) C≡U

  β : ε ⊢ j ≡ⱼ d ∷ C
  β = TmEqIdBeta (TmNat CEmp) (TmZero CEmp) ⊢P ⊢d

  closed : ε ⊢ j ∷ C ⇓ Nat
  closed = nbe ECEmpty ESEmpty runC (ETmJRefl ETmLam (ETmSubst ESbId ETmNat) ETmRefl) (RbTy RbNat)

  unique : proj₁ (normalization (proj₁ (tmEqWf β))) ≡ Nat
  unique = proj₂ (proj₂ (normalization (proj₁ (tmEqWf β)))) closed

-- In the context p : Id Nat 0 0, take P y q = Id (Id Nat 0 y) q q.
-- Both binders occur in the body. A neutral loop stays stuck even
-- though its endpoints coincide and the base also checks at P 0 p.
module OpenPath where
  open Empty

  I = Id Nat Zero Zero
  Γ = ε ◁ I
  p = Var {𝕠} 0
  motiveBody = Id (paths Nat Zero [ drop 1 ]ₑ) (Var 0) (Var 0)
  P = Lam object (Lam object motiveBody)
  Q = Lam object (Lam object (Id (Id Nat Zero (Var 1)) (Var 0) (Var 0)))
  C = P ∙[ object ] Zero ∙[ object ] p
  j = J Nat Zero Zero P Refl p
  j′ = J Nat Zero Zero Q Refl p

  ⊢I : ε ⊢ I
  ⊢I = tyRussel (TmId (TmNat CEmp) (TmZero CEmp) (TmZero CEmp))

  ⊢Γ = ctxExt ⊢I

  ⊢p : Γ ⊢ p ∷ I
  ⊢p = let
      wk = display ⊢I
      push = TmEqIdSubst (TmNat CEmp) (TmZero CEmp) (TmZero CEmp) wk
      zeroEq = tmEqConv' (TmEqZeroSubst wk) (tyEqNatSubst wk)
      norm = TmEqId (TmEqNatSubst wk) zeroEq zeroEq
    in TmTyConv (TmVarᶻ ⊢I) (tyEqRussel (TmEqTrans push norm))

  ⊢P : Γ ⊢ P ∷ Motive Nat Zero univ₀
  ⊢P = let
      paths₀ = tyPaths (TmNat ⊢Γ) (TmZero ⊢Γ)
      wk = display (tyRussel paths₀)
      path = TmVarᶻ (tyRussel paths₀)
    in TmLam (TmLam (TmId (TmTyConv (TmSubst paths₀ wk) (tyEqUSubst wk)) path path))

  T = VId VNat VZero VZero
  loop = ↑ NVar 0 ∷ T
  ρ = [] ++ loop

  ↑Γ : ↑ Γ ⇝ ρ
  ↑Γ = ECExt ECEmpty (ETmId ETmNat ETmZero ETmZero) ESEmpty

  body : ∀ {y q} → ⟦ motiveBody ⟧ ρ ++ y ++ q ⇝ VId (VId VNat VZero y) q q
  body = let
      wk = ESbDropₛ ESbId
      paths′ = ETmId (ETmSubst wk ETmNat) (ETmSubst wk ETmZero) ETmVarᶻ
    in ETmId (ETmSubst (ESbDropₛ ESbId) paths′) ETmVarᶻ ETmVarᶻ

  run : ∀ {q v} → ⟦ q ⟧ ρ ⇝ v → ⟦ P ∙[ object ] Zero ∙[ object ] q ⟧ ρ ⇝ VId T v v
  run q = ETmApp (ETmApp ETmLam ETmZero (EAppBeta (EClosure₁ ETmLam))) q (EAppBeta (EClosure₁ body))

  ⊢base : Γ ⊢ Refl ∷ P ∙[ object ] Zero ∙[ object ] Refl
  ⊢base = let
      z = TmZero ⊢Γ
      r = TmRefl z
      D = tyRussel (motiveResult (TmNat ⊢Γ) z z ⊢P r)
      rb = RbId (RbId RbNat RbZero RbZero) RbRefl RbRefl
      eq = correctnessTy D (nbeTy ↑Γ (ESExt ESEmpty) (run ETmRefl) rb)
    in tmTyConv' (TmRefl r) eq

  ⊢j : Γ ⊢ j ∷ C
  ⊢j = TmJ (TmNat ⊢Γ) (TmZero ⊢Γ) (TmZero ⊢Γ) ⊢P ⊢base ⊢p

  stuck : Γ ⊢ j ∷ C ⇓ j′
  stuck = let
      runJ = ETmJN ETmLam ETmRefl ETmVarᶻ (ETmId ETmNat ETmZero ETmZero)
                   (run ETmRefl) (run ETmVarᶻ)
      rbBody = RbId (RbId RbNat RbZero (RbNNat RbNVar)) (RbNId RbNVar) (RbNId RbNVar)
      rbP = RbMotive (EAppBeta (EClosure₁ ETmLam)) (EAppBeta (EClosure₁ body)) rbBody
      rbJ = RbNJ (RbId RbNat RbZero RbZero) rbP RbRefl RbNVar
    in nbe ↑Γ (ESExt ESEmpty) (run ETmVarᶻ) runJ (RbNId rbJ)

  normalForm : Γ ⊢ j ≡ⱼ j′ ∷ C
  normalForm = correctness ⊢j stuck

  ⊢reflAtTarget : Γ ⊢ Refl ∷ C
  ⊢reflAtTarget = let
      rb = RbId (RbId RbNat RbZero RbZero) (RbNId RbNVar) (RbNId RbNVar)
      eq = correctnessTy (tmWfTy ⊢j) (nbeTy ↑Γ (ESExt ESEmpty) (run ETmVarᶻ) rb)
    in tmTyConv' (TmRefl ⊢p) eq

  -- Completeness and determinism separate the two well-typed terms
  -- by their normal forms. The same argument separates p from Refl.
  private
    sameReadback : ∀ {A a b a′ b′ : Obj} → Γ ⊢ a ≡ⱼ b ∷ A →
      Γ ⊢ a ∷ A ⇓ a′ → Γ ⊢ b ∷ A ⇓ b′ → a′ ≡ b′
    sameReadback eq l r with completeness eq
    ... | _ , (left , right) , _ = PropositionalEq.≡-trans (nbeDet l left) (nbeDet right r)

  noLoopReduction : Γ ⊢ j ≡ⱼ Refl ∷ C → ⊥
  noLoopReduction eq with () ← sameReadback eq stuck
    (nbe ↑Γ (ESExt ESEmpty) (run ETmVarᶻ) ETmRefl RbRefl)

  noPathEta : Γ ⊢ p ≡ⱼ Refl ∷ I → ⊥
  noPathEta eq with () ← sameReadback eq
    (nbe ↑Γ (ESExt ESEmpty) (ETmId ETmNat ETmZero ETmZero) ETmVarᶻ (RbNId RbNVar))
    (nbe ↑Γ (ESExt ESEmpty) (ETmId ETmNat ETmZero ETmZero) ETmRefl RbRefl)
