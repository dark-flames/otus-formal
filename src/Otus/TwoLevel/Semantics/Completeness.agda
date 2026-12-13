{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness where

open import Otus.TwoLevel.Semantics.Completeness.Relation public
open import Otus.TwoLevel.Semantics.Completeness.Validity public
open import Otus.TwoLevel.Semantics.Completeness.Rules.Subst public
open import Otus.TwoLevel.Semantics.Completeness.Rules.Sigma public
open import Otus.TwoLevel.Semantics.Completeness.Rules.Bridge public
open import Otus.TwoLevel.Semantics.Completeness.Rules.Id public
open import Otus.TwoLevel.Semantics.Completeness.Rules.J public
open import Otus.TwoLevel.Semantics.Completeness.Rules.Nat public
open import Otus.TwoLevel.Semantics.Completeness.Rules.Pi public
open import Otus.TwoLevel.Semantics.Completeness.Rules.Adjunction public
open import Otus.TwoLevel.Semantics.Completeness.Fundamental public

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
import Otus.TwoLevel.Syntax.Typed.Base as T
import Otus.TwoLevel.Syntax.Typed.Presupposition.Fund as P
import Otus.TwoLevel.Syntax.Typed.Presupposition.WfCtx as Wf
open import Otus.TwoLevel.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Evaluation

open Product
open PropositionalEq
open Related

private
  variable
    Γ : Context
    a b A B : Tm _

-- Definitional equality has a unique common type or term normal form.
completenessTy : Γ T.⊢ A ≡ⱼ B → ∃! _≡_ (λ C → (Γ ⊢ A ⇓ᵗʸ C) × (Γ ⊢ B ⇓ᵗʸ C))
completenessTy Γ⊢A≡B = let
    Γ⊢A≡B′ = P.tyEqFund Γ⊢A≡B
    ctxValid ρ x ↑Γ⇝ρ ∥ρ∥≡x ρ~ρ = validCtx (Wf.tyEqWfCtx Γ⊢A≡B′)
    u , Γ⊨A≡B = validTypeEq Γ⊢A≡B′
    A~B = Γ⊨A≡B ρ~ρ
    C , ⌈T⌉≡C , ⌈U⌉≡C = Readback.readType u (result A~B) x
    Γ⊢A⇓C = nbeTy ↑Γ⇝ρ ∥ρ∥≡x (runₗ A~B) ⌈T⌉≡C
    Γ⊢B⇓C = nbeTy ↑Γ⇝ρ ∥ρ∥≡x (runᵣ A~B) ⌈U⌉≡C
  in C , (Γ⊢A⇓C , Γ⊢B⇓C) , λ { (Γ⊢A⇓D , _) → nbeTyDet Γ⊢A⇓C Γ⊢A⇓D }

completeness : Γ T.⊢ a ≡ⱼ b ∷ A → ∃! _≡_ (λ c → (Γ ⊢ a ∷ A ⇓ c) × (Γ ⊢ b ∷ A ⇓ c))
-- At the reflected environment, complete gives a common readback c.
-- A second common readback gives a second run on a, so nbeDet identifies it with c.
completeness Γ⊢a≡b∷A = let
    Γ⊢a≡b∷A′ = P.tmEqFund Γ⊢a≡b∷A
    ⊨Γ = validCtx (Wf.tmEqWfCtx Γ⊢a≡b∷A′)
    c , Γ⊢a⇓c , Γ⊢b⇓c = complete ⊨Γ (validTermEq Γ⊢a≡b∷A′)
  in c , (Γ⊢a⇓c , Γ⊢b⇓c) , λ { (Γ⊢a⇓d , _) → nbeDet Γ⊢a⇓c Γ⊢a⇓d }
