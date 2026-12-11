{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Relation.Interpretation where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Neutral
open import Otus.Semantics.Completeness.Relation.Normal
open import Otus.Semantics.Completeness.Relation.Nat
open import Otus.Semantics.Completeness.Relation.Univ
open import Data.Nat.Base using (_<′_; <′-base; <′-step)

open Product
open PropositionalEq
open Related
open Layer using (PERUnivNat; PERUnivNe; PERUnivUniv; PERUnivPi)

private
  variable
    i j : ℕ
    T U t u : Value
    n m : Neutral

TypeReadback : Value → Value → Set
TypeReadback T U = ∀ x → Σ[ A ∈ Type ] ⌈ T ⌉ᵗʸ x ≡ᵣ A × ⌈ U ⌉ᵗʸ x ≡ᵣ A

private
  natReadback : PERNat t u → PERNf (↓ t ∷ VNat) (↓ u ∷ VNat)
  natReadback PERZero x = Zero , RbZero , RbZero
  natReadback (PERSuc p) x = let a , l , r = natReadback p x in Succ a , RbSucc l , RbSucc r
  natReadback (PERNatRefl p) x = let a , l , r = p x in a , RbNNat l , RbNNat r

module Compatibility (i : ℕ)
  (smaller : ∀ {j T U} → j <′ i → PERUniv (univ j) T U → TypeReadback T U) where

  readType : (p : PERUniv (univ i) T U) → TypeReadback T U
  reflectNe : (p : PERUniv (univ i) T U) → n ~ m ∈ Ne →
    At.El (univ i) p (↑ n ∷ T) (↑ m ∷ U)
  readTerm : (p : PERUniv (univ i) T U) → At.El (univ i) p t u → PERNf (↓ t ∷ T) (↓ u ∷ U)

  readType PERUnivNat x = Nat , RbNat , RbNat
  readType (PERUnivNe p) x = let a , l , r = p x in a , RbNTy l , RbNTy r
  readType (PERUnivUniv p) x = _ , RbUniv , RbUniv
  readType (PERUnivPi dom cod) x = let
      fresh = reflectNe dom (λ k → _ , RbNVar {y = x} , RbNVar)
      fibers = cod fresh
      A , l , r = readType dom x
      B , l′ , r′ = readType (result fibers) (suc x)
    in Pi A B , RbPi l (runₗ fibers) l′ , RbPi r (runᵣ fibers) r′

  reflectNe PERUnivNat eq = PERNatRefl eq
  reflectNe (PERUnivNe p) eq = reflected eq
  reflectNe (PERUnivUniv p) eq rewrite below≡ p = PERUnivNe eq
  reflectNe (PERUnivPi dom cod) eq arg = let
      fibers = cod arg
      appNe = λ x → let f , l , r = eq x
                        a , l′ , r′ = readTerm dom arg x
                    in f ∙ a , RbNApp l l′ , RbNApp r r′
    in related (EAppN (runₗ fibers)) (EAppN (runᵣ fibers)) (reflectNe (result fibers) appNe)

  readTerm PERUnivNat = natReadback
  readTerm (PERUnivNe _) (reflected p) x = let a , l , r = p x in a , RbNe l , RbNe r
  readTerm (PERUnivUniv p) eq x = let a , l , r = smaller p (decodeUniv (PERUnivUniv p) eq) x
    in a , RbTy l , RbTy r
  readTerm (PERUnivPi dom cod) f x = let
      fresh = reflectNe dom (λ k → _ , RbNVar {y = x} , RbNVar)
      fibers = cod fresh
      app = f fresh
      a , l , r = readTerm (result fibers) (result app) (suc x)
    in Lam a , RbLam (runₗ app) (runₗ fibers) l , RbLam (runᵣ app) (runᵣ fibers) r

private
  smaller : ∀ i {j T U} → j <′ i → PERUniv (univ j) T U → TypeReadback T U
  smaller zero ()
  smaller (suc i) <′-base = Compatibility.readType i (smaller i)
  smaller (suc i) (<′-step p) = smaller i p

module Readback (u : Universe) = Compatibility (Universe.level u) (smaller (Universe.level u))
