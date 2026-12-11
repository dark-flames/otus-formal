{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness where

open import Otus.Semantics.Soundness.Weakening public
open import Otus.Semantics.Soundness.Nat public
open import Otus.Semantics.Soundness.Relation public
open import Otus.Semantics.Soundness.Stability public
open import Otus.Semantics.Soundness.Coherence public
open import Otus.Semantics.Soundness.Reflection public
open import Otus.Semantics.Soundness.Environment public
open import Otus.Semantics.Soundness.Conversion public
open import Otus.Semantics.Soundness.Fundamental public

open import Otus.Syntax.Untyped
import Otus.Syntax.Typed.Base as T
import Otus.Syntax.Typed.Presupposition.Fund as P
import Otus.Syntax.Typed.Presupposition.WfCtx as Wf
open import Otus.Semantics.Normal.Normalization

private
  variable
    Γ : Context
    a b A B : Term

-- The computed type or term is judgmentally equal to its source.
correctnessTy : Γ T.⊢ A → Γ ⊢ A ⇓ᵗʸ B → Γ T.⊢ A ≡ⱼ B
correctnessTy Γ⊢A Γ⊢A⇓B = let
    Γ⊢A′ = P.tyFund Γ⊢A
    ⊨Γ = fundCtx (Wf.tyWfCtx Γ⊢A′)
  in readTypeInstance Γ⊢A ⊨Γ (fundType Γ⊢A′) Γ⊢A⇓B

correctness : Γ T.⊢ a ∷ A → Γ ⊢ a ∷ A ⇓ b → Γ T.⊢ a ≡ⱼ b ∷ A
-- Instantiate fundTerm at the identity substitution. readInstance aligns
-- its evaluation with the one in the supplied NbE derivation.
correctness Γ⊢a∷A Γ⊢a⇓b = let
    Γ⊢a∷A′ = P.tmFund Γ⊢a∷A
    ⊨Γ = fundCtx (Wf.tmWfCtx Γ⊢a∷A′)
  in readInstance Γ⊢a∷A ⊨Γ (fundTerm Γ⊢a∷A′) Γ⊢a⇓b
