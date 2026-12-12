{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Relation.Nat where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Neutral

open import Data.Nat.Properties using (n∸n≡0)

open Relation
open Level using (Level; 0ℓ)
open PropositionalEq
open Product

private
  variable
    t u v : Value
    n m : Neutral

data PERNat : Rel Value 0ℓ where
  PERZero : VZero ~ VZero ∈ᵣ PERNat
  PERSuc : t ~ u ∈ᵣ PERNat
    → VSucc t ~ VSucc u ∈ᵣ PERNat
  PERNatRefl : n ~ m ∈ Ne
    → ↑ n ∷ VNat ~ ↑ m ∷ VNat ∈ᵣ PERNat


open IsPartialEquivalence {{...}}
private
  perNatSym : t ~ u ∈ᵣ PERNat → u ~ t ∈ᵣ PERNat
  perNatSym p with p
  ...| PERZero = PERZero
  ...| PERSuc q = PERSuc (perNatSym q)
  ...| PERNatRefl q = PERNatRefl (sym q)

  perNatTrans : t ~ u ∈ᵣ PERNat → u ~ v ∈ᵣ PERNat → t ~ v ∈ᵣ PERNat
  perNatTrans p q with p | q
  ...| PERZero | PERZero = PERZero
  ...| PERSuc p' | PERSuc q' = PERSuc (perNatTrans p' q')
  ...| PERNatRefl p' | PERNatRefl q' = PERNatRefl (trans p' q')

instance
  perNat : IsPartialEquivalence PERNat
  sym {{ perNat }} = perNatSym
  trans {{ perNat }} = perNatTrans 

⟦Nat⟧ : PER Value 0ℓ
⟦Nat⟧ = record {rel = PERNat ; isPER = perNat }
-- The identity eliminator is judgmentally equal to its scrutinee, including
-- when that scrutinee is neutral in an open context.
natEtaEval : ∀ {ρ} → t ~ u ∈ ⟦Nat⟧ →
  Σ[ v ∈ Value ] NatElim⟨ ⟨ Nat ⟩ ρ ∣ VZero ∣ ⟨ Succ (Var 0) ⟩ ρ ∣ t ⟩⇝ v × v ~ u ∈ ⟦Nat⟧
natEtaEval PERZero = VZero , ENatElimZero , PERZero
natEtaEval (PERSuc p) = let v , elim , eq = natEtaEval p
  in VSucc v , ENatElimSucc elim (EClosure₂ (ETmSucc ETmVarᶻ)) , PERSuc eq
natEtaEval {ρ = ρ} (PERNatRefl {n} {m} p) = _ , ENatElimN (EClosure₁ ETmNat) , PERNatRefl read
  where
    read : NNatElim (⟨ Nat ⟩ ρ) VZero (⟨ Succ (Var 0) ⟩ ρ) n ~ m ∈ Ne
    read x with p x
    ... | c , left , right = c , RbNNatElim (EClosure₁ ETmNat) RbNat (EClosure₁ ETmNat) RbZero
      (EClosure₁ ETmNat) (EClosure₂ (ETmSucc ETmVarᶻ))
      (RbSucc (RbNNat (quoteNeConv (cong Var (n∸n≡0 x)) RbNVar))) left , right
