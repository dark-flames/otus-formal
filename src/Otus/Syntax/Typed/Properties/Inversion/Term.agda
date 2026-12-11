{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Typed.Properties.Inversion.Term where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Syntax.Typed.Base
open import Otus.Syntax.Typed.Presupposition.Fund
open import Otus.Syntax.Typed.Presupposition.Erase
import Otus.Syntax.Typed.Presupposition.Inversion.Term as P
import Otus.Syntax.Typed.Presupposition.Base as P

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

private
  eraseConversion : Conversion (P._⊢_≡ⱼ_ Γ) A B → Conversion (_⊢_≡ⱼ_ Γ) A B
  eraseConversion = mapConversion (λ X → X) (λ eq → equal (tyEqErase eq)) (λ u → raise)

piTmInversion : Γ ⊢ Pi A B ∷ T → Γ ⊢ A × Γ ◁ A ⊢ B
piTmInversion p = let wfA , wfB = P.piTmInversion (tmFund p) in tyErase wfA , tyErase wfB

varTmInversion : Γ ⊢ Var x ∷ T
  → Σ[ inv ∈ VarExistence Γ x ]
    Conversion (_⊢_≡ⱼ_ Γ) (VarExistence.A inv [ drop (suc x) ]ₑ) T
varTmInversion p = let
    P.varExist Δ A wfA dropSX dropX , steps = P.varTmInversion (tmFund p)
  in varExist Δ A (tyErase wfA) (sbErase dropSX) (sbErase dropX) , eraseConversion steps

succTmInversion : Γ ⊢ Succ a ∷ T → Γ ⊢ a ∷ Nat × Conversion (_⊢_≡ⱼ_ Γ) Nat T
succTmInversion p = let a , steps = P.succTmInversion (tmFund p) in tmErase a , eraseConversion steps

natElimTmInversion : Γ ⊢ NatElim A a b c ∷ T
    → (Γ ◁ Nat ⊢ A) ×
      (Γ ⊢ a ∷ A [ idₛ ◀ Zero ]ₑ) ×
      (Γ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ) ×
      (Γ ⊢ c ∷ Nat) × Conversion (_⊢_≡ⱼ_ Γ) (A [ idₛ ◀ c ]ₑ) T
natElimTmInversion p = let wfA , z , s , n , steps = P.natElimTmInversion (tmFund p)
  in tyErase wfA , tmErase z , tmErase s , tmErase n , eraseConversion steps
