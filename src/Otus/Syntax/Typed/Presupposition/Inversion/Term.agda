{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Typed.Presupposition.Inversion.Term where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Syntax.Typed.Presupposition.Base
open import Otus.Syntax.Typed.Presupposition.Utils
open import Otus.Syntax.Typed.Presupposition.WfCtx
open import Otus.Syntax.Typed.Presupposition.Relation
open import Otus.Syntax.Typed.Presupposition.Reason
open import Otus.Syntax.Typed.Presupposition.Inversion.Base
open import Otus.Syntax.Typed.Presupposition.Inversion.Context

open import Otus.Syntax.Typed.Cumulativity

open PropositionalEq
open Product

record VarExistence ( Γ : Context ) ( x : ℕ ) : Set where
  constructor varExist 
  field
    Γ' : Context
    A : Type
    Γ'⊢A : Γ' ⊢ A
    Γ⊢dropSX⇒Γ' : Γ ⊢ drop (suc x) ⇒ Γ'
    Γ⊢dropX⇒Γ'◁A : Γ ⊢ drop x ⇒ Γ' ◁ A

private
  variable
    x : ℕ
    u u₁ : Universe
    Γ : Context
    A B T : Type
    a b c : Term

piTmInversion : Γ ⊢ Pi A B ∷ T
  → Γ ⊢ A × Γ ◁ A ⊢ B
piTmInversion tm with tm
...| TmPi Γ⊢A∈u₁ Γ◁A⊢B∈u₂ = tyRussel Γ⊢A∈u₁ , tyRussel Γ◁A⊢B∈u₂
...| TmCum {_} {_} {u} Γ⊢PiAB∈u = piTmInversion Γ⊢PiAB∈u
...| TmTyConv Γ⊢PiAB∷T _ =  piTmInversion Γ⊢PiAB∷T

-- Inversion returns the declared type together with the steps used to type
-- the variable at T. In particular, raising a universe is directional.
varTmInversion : Γ ⊢ Var x ∷ T
  → Σ[ inv ∈ VarExistence Γ x ]
    Conversion (_⊢_≡ⱼ_ Γ) (VarExistence.A inv [ drop (suc x) ]ₑ) T
varTmInversion (TmVarᶻ wfA) = varExist _ _ wfA (display wfA) (SbId (ctxExt wfA)) , same
varTmInversion (TmVarˢ {Γ} {x} varD wfB) = let
    varExist Γ' A wfA dropSX dropX , steps = varTmInversion varD
    wk = display wfB
    comp = tyEqSubstSubst wfA dropSX wk
    dropEq = tyEqSubst₂ wfA (SbComp dropSX wk) (SbEqDropComp dropSX wk)
    weakened = mapConversion (λ X → X [ drop 1 ]ₑ) (λ eq → equal (tyEqSubst₁ eq wk))
      (λ u → equal (tyEqUSubst wk) then raise then equal (tyEqSym (tyEqUSubst wk))) steps
  in varExist Γ' A wfA (SbDropˢ dropSX wfB) (SbDropˢ dropX wfB) ,
     equal (tyEqSym (tyEqTrans comp dropEq)) then weakened
varTmInversion (TmCum p) = let inv , steps = varTmInversion p in inv , steps then raise
varTmInversion (TmTyConv p eq) = let inv , steps = varTmInversion p in inv , steps then equal eq

succTmInversion : Γ ⊢ Succ a ∷ T → Γ ⊢ a ∷ Nat × Conversion (_⊢_≡ⱼ_ Γ) Nat T
succTmInversion (TmSucc p) = p , same
succTmInversion (TmCum p) = let a , steps = succTmInversion p in a , steps then raise
succTmInversion (TmTyConv p eq) = let a , steps = succTmInversion p in a , steps then equal eq

natElimTmInversion : Γ ⊢ NatElim A a b c ∷ T
    → (Γ ◁ Nat ⊢ A) ×
      (Γ ⊢ a ∷ A [ idₛ ◀ Zero ]ₑ) ×
      (Γ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ) ×
      (Γ ⊢ c ∷ Nat) × Conversion (_⊢_≡ⱼ_ Γ) (A [ idₛ ◀ c ]ₑ) T
natElimTmInversion (TmNatElim wfA z s n) = wfA , z , s , n , same
natElimTmInversion (TmCum p) = let wfA , z , s , n , steps = natElimTmInversion p
  in wfA , z , s , n , steps then raise
natElimTmInversion (TmTyConv p eq) = let wfA , z , s , n , steps = natElimTmInversion p
  in wfA , z , s , n , steps then equal eq
