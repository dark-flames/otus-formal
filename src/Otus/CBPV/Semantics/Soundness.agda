{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Semantics.Soundness where

open import Otus.CBPV.Semantics.Soundness.Weakening public
open import Otus.CBPV.Semantics.Soundness.Relation public
open import Otus.CBPV.Semantics.Soundness.Stability public
open import Otus.CBPV.Semantics.Soundness.Coherence public
open import Otus.CBPV.Semantics.Soundness.Reflection public
open import Otus.CBPV.Semantics.Soundness.Environment public
open import Otus.CBPV.Semantics.Soundness.Conversion public
open import Otus.CBPV.Semantics.Soundness.Fundamental public

open import Otus.CBPV.Syntax.Untyped
import Otus.CBPV.Syntax.Typed.Base as T
import Otus.CBPV.Syntax.Typed.Presupposition.Fund as P
import Otus.CBPV.Syntax.Typed.Presupposition.WfCtx as Wf
open import Otus.CBPV.Semantics.Normal.Normalization

private
  variable
    Γ : Context
    a b A B : Tm _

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
