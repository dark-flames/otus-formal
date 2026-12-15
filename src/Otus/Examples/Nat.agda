{-# OPTIONS --without-K --safe #-}
module Otus.Examples.Nat where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Bridge
open import Otus.Semantics hiding (ctxExt)

open Product
open Empty
open PropositionalEq using (refl)

-- In a context with a number and a piece of code, add twice the
-- number in the code to the first number. The computation is stuck
-- until the code is supplied. The step uses the induction hypothesis.
Θ = Nat ▷ εₜ
Δ = ε ◁ Nat
Γ = Δ ◁ Lift Θ
base = Var {𝕠} 1
input = Fst (SpliceVal Θ (Var 0))
step = Succ (Succ (Var 0))
term = NatElim Nat base step input

shape : ∀ {Ξ} → ⊢ Ξ → Ξ ⊢ₜ Θ ∈ᵤ univ₀
shape wf = TeleCons (TmNat wf) (TeleEmpty (ctxExt (tyNat wf)))

code : Δ ⊢ Lift Θ
code = tyRussel (LiftForm (shape (ctxExt (tyNat CEmp))))

codeSub : ∀ {Ξ σ} → Ξ ⊢ σ ⇒ Δ → Ξ ⊢ Lift Θ [ σ ]ₑ ≡ⱼ Lift Θ
codeSub g = tyEqRussel (TmEqTrans (LiftSubst (shape (sbWfCodomain g)) g)
  (TmEqLiftT (TmEqSig₁ (TmEqNatSubst g))))

⊢base : Γ ⊢ base ∷ Nat
⊢base = natVarˢ (natVarᶻ CEmp) code

⊢input : Γ ⊢ input ∷ Nat
⊢input = let
    wf = ctxExt code
    c = TmTyConv (TmVarᶻ code) (codeSub (display code))
  in TmFst₁ (tyNat wf) (TmSpliceVal (shape wf) c)

⊢term : Γ ⊢ term ∷ Nat
⊢term = let
    N = tyNat (ctxExt code)
    M = tyNat (ctxExt N)
    z = tmTyConv' ⊢base (tyEqNatSubst (section N (TmZero (ctxExt code))))
    next = TmSucc (natVarˢ (natVarᶻ (ctxExt code)) M)
    h = natVarᶻ (ctxExt N)
    s = tmTyConv' (TmSucc (TmSucc h)) (tyEqNatSubst (sbExtNat (drop2 N M) next))
  in TmTyConv (TmNatElim M z s ⊢input) (tyEqNatSubst (section N ⊢input))

-- The two fresh levels for the step follow both original binders.
-- The object base still has index 1 across the intervening meta value.
ρ = [] ++ (↑ NVar 0 ∷ VNat) ++ (↑ NVar 1 ∷ VLift (VSig₁ VNat))

ctx : ↑ Γ ⇝ ρ
ctx = ECExt (ECExt ECEmpty ETmNat ESEmpty) (ETmLift (ETmSig₁ ETmNat)) (ESExt ESEmpty)

stuck : Γ ⊢ term ∷ Nat ⇓ term
stuck = let
    scrutinee = ETmFst (ETmSplice (ETmSig₁ ETmNat) (ETmRet ETmVarᶻ) ESpliceRetN) ESingleN
    run = ETmNatElim (ETmVarˢ ETmVarᶻ _) scrutinee (ENatElimN (EClosure₁ ETmNat))
    rb = RbNNatElim (EClosure₁ ETmNat) RbNat
           (EClosure₁ ETmNat) (RbNNat RbNVar) (EClosure₁ ETmNat)
           (EClosure₂ (ETmSucc (ETmSucc ETmVarᶻ))) (RbSucc (RbSucc (RbNNat RbNVar)))
           (RbNFst (RbNSplice (RbSig₁ RbNat) (RbRet (RbNLift RbNVar))))
  in nbe ctx (ESExt (ESExt ESEmpty)) ETmNat run (RbNNat rb)

noReduction : Γ ⊢ term ≡ⱼ base ∷ Nat → ⊥
noReduction eq with completeness eq
... | _ , (l , r) , _ with refl ← nbeDet stuck l
  with () ← nbeDet r (nbe ctx (ESExt (ESExt ESEmpty)) ETmNat (ETmVarˢ ETmVarᶻ _) (RbNNat RbNVar))

-- Supply 2 and a quotation of the singleton record containing 1.
-- Splicing, projection and both natural number equations now compute.
two = Succ (Succ Zero)
four = Succ (Succ two)
σ = idₛ ◀ two ◀ Quote (Tuple₁ (Succ Zero))

⊢σ : ε ⊢ σ ⇒ Γ
⊢σ = let
    one = TmSucc (TmZero CEmp)
    g = section (tyNat CEmp) (TmSucc one)
    q = QuoteIntro {Θ = Θ} (TmTuple₁ one)
  in SbExt g code (tmTyConv' q (codeSub g))

closed : ε ⊢ term [ σ ]ₑ ∷ Nat ⇓ four
closed = let
    g = ESbExt (ESbExt ESbId (ETmSucc (ETmSucc ETmZero))) (ETmQuote (ETmTuple₁ (ETmSucc ETmZero)))
    scrutinee = ETmFst (ETmSplice (ETmSig₁ ETmNat) (ETmRet ETmVarᶻ) ESplice) ESingle
    rec = ENatElimSucc ENatElimZero (EClosure₂ (ETmSucc (ETmSucc ETmVarᶻ)))
    run = ETmNatElim (ETmVarˢ ETmVarᶻ _) scrutinee rec
  in nbe ECEmpty ESEmpty ETmNat (ETmSubst g run) (RbSucc (RbSucc (RbSucc (RbSucc RbZero))))

result : ε ⊢ term [ σ ]ₑ ≡ⱼ four ∷ Nat
result = correctness (TmTyConv (TmSubst ⊢term ⊢σ) (tyEqNatSubst ⊢σ)) closed
