{-# OPTIONS --without-K --safe #-}
module Otus.Effects.Signature where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Computation using (F; TmF)
open Finite using (Fin)
open Product

-- Declarations use the pure value telescopes of the kernel. Parameters
-- are closed. An operation can depend on them, and its nonempty result
-- can also depend on all arguments. Finite table positions are names.
record Operation (Δ : Context) (u : Universe) : Set where
  constructor operation
  field
    arguments : Tele 𝕞
    first : Val
    rest : Tele 𝕞
    argsWf : Δ ⊢ₜ arguments ∈ᵤ u
    resultWf : Δ ◁ₜ arguments ⊢ₜ first ▷ rest ∈ᵤ u

record Declaration : Set where
  constructor declare
  field
    level : Universe
    parameters : Tele 𝕞
    paramsWf : ε ⊢ₜ parameters ∈ᵤ level
    count : ℕ
    operations : Fin count → Operation (ε ◁ₜ parameters) level

Signature : ℕ → Set
Signature n = Fin n → Declaration

-- A parameter record is a substitution into the declaration telescope.
-- Composing substitutions handles open records and dependent fields.
module Table {n : ℕ} (S : Signature n) where
  EffectId = Fin n
  open Declaration
  open Operation

  Params : EffectId → Context
  Params i = ε ◁ₜ parameters (S i)

  Op : EffectId → Set
  Op i = Fin (count (S i))

  module At (i : EffectId) (l : Op i) where
    op = operations (S i) l

    Args : Context → Substitution → Rec 𝕞 → Set
    Args Γ p xs = Fields Γ p (arguments op) xs

    Result : Substitution → Rec 𝕞 → Comp
    Result p xs = F (first op) (rest op) [ p ◀ᵣ xs ]ₑ

    private variable
      Γ Δ : Context
      p q σ : Substitution
      xs : Rec 𝕞

    resultType : Γ ⊢ p ⇒ Params i → Args Γ p xs → Γ ⊢ Result p xs
    resultType t a = tySubst (tyRussel (TmF (resultWf op))) (extendFields (argsWf op) t a)

    -- The same arguments type-check at the handler parameters, with the
    -- same dependent result type for resumption.
    convert : Γ ⊢ p ≡ⱼ q ⇒ Params i → Args Γ p xs →
      Args Γ q xs × (Γ ⊢ Result p xs ≡ⱼ Result q xs)
    convert eq a = let
        args = argsWf op
        full = extendFields args (proj₁ (sbEqWf eq)) a
        same = extendCong args eq a
      in fieldsConv args eq a , tyEqSubst₂ (tyRussel (TmF (resultWf op))) full same

    reindex : Γ ⊢ p ⇒ Params i → Args Γ p xs → Δ ⊢ σ ⇒ Γ →
      Args Δ (p ∘ σ) (xs [ σ ]ᵣ) × (Δ ⊢ Result p xs [ σ ]ₑ ≡ⱼ Result (p ∘ σ) (xs [ σ ]ᵣ))
    reindex t a s = let
        args = argsWf op
        D = tyRussel (TmF (resultWf op))
        full = extendFields args t a
        same = extendComp args t a s
      in fieldsSubst args t a s ,
        tyEqTrans (tyEqSubstSubst D full s) (tyEqSubst₂ D (SbComp full s) same)
