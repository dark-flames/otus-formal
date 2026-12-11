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
correctnessTy : Γ T.⊢ A → NbeTy Γ A B → Γ T.⊢ A ≡ⱼ B
correctnessTy p = let ty = P.tyFund p
  in readTypeInstance p (fundCtx (Wf.tyWfCtx ty)) (fundType ty)

correctness : Γ T.⊢ a ∷ A → Nbe Γ A a b → Γ T.⊢ a ≡ⱼ b ∷ A
correctness p = let tm = P.tmFund p
  in readInstance p (fundCtx (Wf.tmWfCtx tm)) (fundTerm tm)
