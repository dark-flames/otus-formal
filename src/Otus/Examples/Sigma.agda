{-# OPTIONS --without-K --safe #-}
module Otus.Examples.Sigma where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Semantics hiding (ctxExt)

open Product
open PropositionalEq using (_≡_)
open Empty

-- A genuine dependency followed by a field of empty tuple type.
-- Its projection must stay neutral, but slicing past it must compute.
B = Id Nat (Var 0) (Var 0)
Θ = Nat ▷ B ▷ Sig₀ ▷ εₜ
S = Sig Θ

⊢B : ε ◁ Nat ⊢ B ∈ᵤ univ₀
⊢B = TmId (TmNat (ctxExt (tyNat CEmp))) (natVarᶻ CEmp) (natVarᶻ CEmp)

⊢Θ : ε ⊢ₜ Θ ∈ᵤ univ₀
⊢Θ = let Y = ctxExt (tyRussel ⊢B)
  in TeleCons (TmNat CEmp) (TeleCons ⊢B (TeleCons (TmSig₀ Y) (TeleEmpty (ctxExt (tySig₀ Y)))))

large : ε ⊢ S ∈ᵤ lsuc univ₀
large = TmSig (teleCum ⊢Θ (⊆-lsucᵣ ⊆-refl))

second : Suffix Θ 1 (B ▷ Sig₀ ▷ εₜ)
second = suffixStep suffixHere

third : Suffix Θ 2 (Sig₀ ▷ εₜ)
third = suffixStep second

module Literal where
  xs = Zero ▹ Refl ▹ Tuple₀ ▹ εᵣ
  r = Tuple xs
  γ = idₛ ◀ Zero
  δ = γ ◀ Refl

  ⊢xs : ε ⊢ᵣ xs ∷ Θ
  ⊢xs = let
      z = TmZero CEmp
      N = tyNat CEmp
      g = section N z
      D = tySubst (tyRussel ⊢B) g
      run = ETmSubst (ESbExt ESbId ETmZero) (ETmId ETmNat ETmVarᶻ ETmVarᶻ)
      conv = correctnessTy D (nbeTy ECEmpty ESEmpty run (RbId RbNat RbZero RbZero))
      p = tmTyConv' (TmRefl z) conv
      d = SbExt g (tyRussel ⊢B) p
      e = tmTyConv' (TmTuple₀ CEmp) (tyEqSig₀Subst d)
    in recAt ⊢Θ (cons (tmTyConv' z (tyEqSubstId N)) (cons p (cons e (nil CEmp))))

  ⊢r : ε ⊢ r ∷ S
  ⊢r = TmTuple ⊢xs

  projβ : ε ⊢ Proj r 1 ≡ⱼ Refl ∷ B [ γ ]ₑ
  projβ = ProjBeta ⊢xs second (rnext rstart)

  tailβ : ε ⊢ Tail r 0 ≡ⱼ Tuple (Refl ▹ Tuple₀ ▹ εᵣ) ∷ Sig ((B ▷ Sig₀ ▷ εₜ) [ γ ]ₜ)
  tailβ = TailBeta ⊢xs suffixHere rstart

  tailβ′ : ε ⊢ Tail r 1 ≡ⱼ Tuple₁ Tuple₀ ∷ Sig₁ (Sig₀ [ δ ]ₑ)
  tailβ′ = TailBeta ⊢xs second (rnext rstart)

  sectionOfΘ : ε ⊢ idₛ ◀ᵣ xs ⇒ ε ◁ₜ Θ
  sectionOfΘ with ⊢xs
  ... | recAt t fs = extendFields t (SbId CEmp) fs

private
  same : ∀ {Γ} {a b A x y : Obj} → Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ∷ A ⇓ x → Γ ⊢ b ∷ A ⇓ y → x ≡ y
  same eq l r with completeness eq
  ... | _ , (left , right) , _ = PropositionalEq.≡-trans (nbeDet l left) (nbeDet right r)

  sameNormal : ∀ {Γ} {a b A x : Obj} → Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ∷ A ⇓ x → Γ ⊢ b ∷ A ⇓ x
  sameNormal eq run with completeness eq
  ... | _ , (l , r) , _ with nbeDet run l
  ... | PropositionalEq.refl = r

-- This holds for every telescope with a last field, including when
-- the scrutinee has been converted from a different presentation.
lastNormal : ∀ {ι Γ k} {r A : Entry ι} {Θ} → Γ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ εₜ) →
  Γ ⊢ Tail r k ∷ Sig₀ ⇓ Tuple₀
lastNormal p path with completeness (TailLast p path)
... | _ , (run , nbe _ _ ETmSig₀ ETmTuple₀ RbTuple₀) , _ = run

module EmptyVariable where
  Γ = ε ◁ Sig₀ {𝕠}

  variable₀ : Γ ⊢ Var 0 ∷ Sig₀ {𝕠}
  variable₀ = TmTyConv (TmVarᶻ (tySig₀ CEmp)) (tyEqSig₀Subst (display (tySig₀ CEmp)))

  ↑Γ : ↑ Γ ⇝ [] ++ (↑ NVar 0 ∷ VSig₀ {𝕠})
  ↑Γ = ECExt ECEmpty ETmSig₀ ESEmpty

  stuck : Γ ⊢ Var 0 ∷ Sig₀ {𝕠} ⇓ Var 0
  stuck = nbe ↑Γ (ESExt ESEmpty) ETmSig₀ ETmVarᶻ (RbN₀ RbNVar)

  noEmptyEta : Γ ⊢ Var 0 ≡ⱼ Tuple₀ ∷ Sig₀ {𝕠} → ⊥
  noEmptyEta eq with () ← same eq stuck (nbe ↑Γ (ESExt ESEmpty) ETmSig₀ ETmTuple₀ RbTuple₀)

module OpenTuple where
  Γ = ε ◁ S
  r = Var {𝕠} 0
  expanded = Tuple (Proj r 0 ▹ Proj r 1 ▹ Proj r 2 ▹ εᵣ)

  -- The closure for the rest of the telescope captures its environment.
  -- The variable in Γ has a closed type, while the current copy of S
  -- is evaluated in the extended environment.
  recordType : Env → Object
  recordType ρ = VSigma VNat (⟨ Sig (B ▷ Sig₀ ▷ εₜ) ⟩ ρ)

  ρ = [] ++ (↑ NVar 0 ∷ recordType [])
  ↑Γ : ↑ Γ ⇝ ρ
  ↑Γ = ECExt ECEmpty (ETmSigma ETmNat _) ESEmpty

  readS : ∀ {θ} → ⌈ recordType θ ⌉ᵗʸ 1 ≡ᵣ S
  readS = RbSigma RbNat (EClosure₁ (ETmSigma (ETmId ETmNat ETmVarᶻ ETmVarᶻ) _))
    (RbSigma (RbId RbNat (RbNNat RbNVar) (RbNNat RbNVar)) (EClosure₁ (ETmSig₁ ETmSig₀)) (RbSig₁ RbSig₀))

  ⊢r : Γ ⊢ r ∷ S
  ⊢r = let
      D = tySig ⊢Θ
      wk = display D
      run = ETmSubst (ESbDropₛ ESbId) (ETmSigma ETmNat _)
      eq = correctnessTy (tySubst D wk) (nbeTy ↑Γ (ESExt ESEmpty) run readS)
    in TmTyConv (TmVarᶻ D) eq

  projectDependent : Γ ⊢ Proj r 1 ∷ B [ idₛ ◀ Proj r 0 ]ₑ
  projectDependent = TmProj ⊢r second

  slice : Γ ⊢ Tail r 0 ∷ Sig ((B ▷ Sig₀ ▷ εₜ) [ idₛ ◀ Proj r 0 ]ₜ)
  slice = TmTail ⊢r suffixHere

  projFusion : Γ ⊢ Proj (Tail r 0) 0 ≡ⱼ Proj r 1 ∷ B [ prefix r 1 ]ₑ
  projFusion = TmEqTailProj {i = 0} {j = 0} ⊢r second

  tailFusion : Γ ⊢ Tail (Tail r 0) 1 ≡ⱼ Tail r 2 ∷ Sig₀
  tailFusion = TmEqTailTail {i = 0} {j = 1} ⊢r third

  η : Γ ⊢ r ≡ⱼ expanded ∷ S
  η = SigEta {A = Nat} {Θ = B ▷ Sig₀ ▷ εₜ} ⊢r

  readTuple : Γ ⊢ r ∷ S ⇓ expanded
  readTuple = let
      step : ∀ {θ x} → ⟦ ⟨ Sig (B ▷ Sig₀ ▷ εₜ) ⟩ θ ⟧⇐ [ x ]ₐ ⇝
        VSigma (VId VNat x x) (⟨ Sig₁ Sig₀ ⟩ (θ ++ x))
      step = EClosure₁ (ETmSigma (ETmId ETmNat ETmVarᶻ ETmVarᶻ) (Sig₁ Sig₀))
      last : ∀ {θ} {x : Object} → ⟦ ⟨ Sig₁ (Sig₀ {𝕠}) ⟩ θ ⟧⇐ [ x ]ₐ ⇝ VSig₁ VSig₀
      last = EClosure₁ (ETmSig₁ ETmSig₀)
      x = RbNNat (RbNFst RbNVar)
      p = RbNId (RbNFst (RbNSnd RbNVar))
      u = RbN₀ (RbNFst (RbNSnd (RbNSnd RbNVar)))
      tail = RbPair (EPairN last) last p (RbTuple₁ ESingleN u)
    in nbe ↑Γ (ESExt ESEmpty) (ETmSigma ETmNat _) ETmVarᶻ (RbPair (EPairN step) step x tail)

  readExpanded : Γ ⊢ expanded ∷ S ⇓ expanded
  readExpanded = sameNormal η readTuple

  -- The very same neutral provides two observations at Sig₀.
  -- Its last field stays neutral. The suffix after that field is empty.
  fieldType : Γ ⊢ Sig₀ {𝕠} [ prefix r 2 ]ₑ ⇓ᵗʸ Sig₀
  fieldType = let
      first = EPairN (EClosure₁ (ETmSigma (ETmId ETmNat ETmVarᶻ ETmVarᶻ) (Sig₁ Sig₀)))
      step = EPairN (EClosure₁ (ETmSig₁ ETmSig₀))
      g = ESbExt (ESbExt ESbId (ETmFst ETmVarᶻ first)) (ETmFst (ETmSnd ETmVarᶻ first) step)
    in nbeTy ↑Γ (ESExt ESEmpty) (ETmSubst g ETmSig₀) RbSig₀

  ⊢field : Γ ⊢ Proj r 2 ∷ Sig₀
  ⊢field = let p = TmProj ⊢r third
    in TmTyConv p (correctnessTy (tmWfTy p) fieldType)

  readField : Γ ⊢ Proj r 2 ∷ Sig₀ ⇓ Proj r 2
  readField = let
      first = EPairN (EClosure₁ (ETmSigma (ETmId ETmNat ETmVarᶻ ETmVarᶻ) (Sig₁ Sig₀)))
      step = EPairN (EClosure₁ (ETmSig₁ ETmSig₀))
      run = ETmFst (ETmSnd (ETmSnd ETmVarᶻ first) step) ESingleN
    in nbe ↑Γ (ESExt ESEmpty) ETmSig₀ run (RbN₀ (RbNFst (RbNSnd (RbNSnd RbNVar))))

  readEmpty : Γ ⊢ Tuple₀ {𝕠} ∷ Sig₀ ⇓ Tuple₀
  readEmpty = nbe ↑Γ (ESExt ESEmpty) ETmSig₀ ETmTuple₀ RbTuple₀

  noFieldEta : Γ ⊢ Proj r 2 ≡ⱼ Tuple₀ ∷ Sig₀ → ⊥
  noFieldEta eq with () ← same eq readField readEmpty

  t3 : Γ ⊢ Tail r 2 ≡ⱼ Tuple₀ ∷ Sig₀
  t3 = TailLast ⊢r third

  readLast : Γ ⊢ Tail r 2 ∷ Sig₀ ⇓ Tuple₀
  readLast = lastNormal ⊢r third

  fieldIsNotTail : Γ ⊢ Proj r 2 ≡ⱼ Tail r 2 ∷ Sig₀ → ⊥
  fieldIsNotTail eq = noFieldEta (TmEqTrans eq t3)

-- Curry the same telescope. The function returns its second argument,
-- a path whose type depends on the first argument, under one more binder.
module DependentFunction where
  tail = B ▷ Sig₀ ▷ εₜ
  X = B [ drop 1 ]ₑ [ drop 1 ]ₑ
  f = OLam tail (Var 1)
  P = ObjPi Nat tail X
  args = Refl ▹ Tuple₀ ▹ εᵣ
  σ = idₛ ◀ᵣ Literal.xs

  body : ε ◁ₜ Θ ⊢ Var 1 ∷ X
  body = TmVarˢ (TmVarᶻ (tyRussel ⊢B)) (tySig₀ (ctxExt (tyRussel ⊢B)))

  ⊢P : ε ⊢ P
  ⊢P with tmWfTy body
  ... | tyJdg _ D = tyRussel (TmObjPi ⊢Θ D)

  ⊢f : ε ⊢ f ∷ P
  ⊢f = TmOLam ⊢Θ body

  partial : ε ⊢ OApp f Zero εᵣ ∷ ObjPi B (Sig₀ ▷ εₜ) X [ idₛ ◀ Zero ]ₑ
  partial = TmApp ⊢f (TmZero CEmp)

  applied : ε ⊢ OApp f Zero args ∷ X [ σ ]ₑ
  applied = TmOApp (tmWfTy body) ⊢f Literal.⊢xs

  β : ε ⊢ OApp f Zero args ≡ⱼ Var 1 [ σ ]ₑ ∷ X [ σ ]ₑ
  β = ObjPiBeta body Literal.⊢xs

  η : ε ⊢ f ≡ⱼ OExpand Nat tail f ∷ P
  η = ObjPiEta ⊢Θ (tmWfTy body) ⊢f

  read : ε ⊢ OApp f Zero args ∷ X [ σ ]ₑ ⇓ Refl
  read = let
      g = ESbExt (ESbExt (ESbExt ESbId ETmZero) ETmRefl) ETmTuple₀
      path = ETmId ETmNat ETmVarᶻ ETmVarᶻ
      ty = ETmSubst g (ETmSubst (ESbDropₛ ESbId) (ETmSubst (ESbDropₛ ESbId) path))
      a = ETmApp ETmLam ETmZero (EAppBeta (EClosure₁ ETmLam))
      b = ETmApp a ETmRefl (EAppBeta (EClosure₁ ETmLam))
      run = ETmApp b ETmTuple₀ (EAppBeta (EClosure₁ (ETmVarˢ ETmVarᶻ _)))
    in nbe ECEmpty ESEmpty ty run RbRefl

  computes : ε ⊢ OApp f Zero args ≡ⱼ Refl ∷ X [ σ ]ₑ
  computes = correctness applied read
