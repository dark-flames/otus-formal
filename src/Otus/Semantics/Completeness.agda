{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness where

open import Otus.Semantics.Completeness.Relation public
open import Otus.Semantics.Completeness.Validity public
open import Otus.Semantics.Completeness.Rules.Subst public
open import Otus.Semantics.Completeness.Rules.Pi public
open import Otus.Semantics.Completeness.Rules.Nat public
open import Otus.Semantics.Completeness.Fundamental public

open import Otus.Utils
open import Otus.Syntax.Untyped
import Otus.Syntax.Typed.Base as T
import Otus.Syntax.Typed.Presupposition.Fund as P
import Otus.Syntax.Typed.Presupposition.WfCtx as Wf
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Data.Product using (∃!)
open Product
open PropositionalEq
open Related

private
  variable
    Γ : Context
    a b A B : Term

-- Definitional equality has a unique common type or term normal form.
completenessTy : Γ T.⊢ A ≡ⱼ B → ∃! _≡_ (λ C → NbeTy Γ A C × NbeTy Γ B C)
completenessTy p = let
    eq = P.tyEqFund p
    ρ , x , ctx , len , env = validCtx (Wf.tyEqWfCtx eq)
    u , ty = validTypeEq eq
    r = ty env
    C , l , h = Readback.readType u (result r) x
    first = nbeTy ctx len (runₗ r) l
  in C , (first , nbeTy ctx len (runᵣ r) h) , λ pair → nbeTyDet first (proj₁ pair)

completeness : Γ T.⊢ a ≡ⱼ b ∷ A → ∃! _≡_ (λ c → Nbe Γ A a c × Nbe Γ A b c)
completeness p = let
    eq = P.tmEqFund p
    c , l , r = complete (validCtx (Wf.tmEqWfCtx eq)) (validTermEq eq)
  in c , (l , r) , λ pair → nbeDet l (proj₁ pair)
