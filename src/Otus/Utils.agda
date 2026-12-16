{-# OPTIONS --without-K --safe #-}

module Otus.Utils where

module Relation where
  open import Relation.Binary using (Reflexive; Total; Antisymmetric) public
  open import Relation.Binary using (Rel; REL; _⇔_; IsPartialEquivalence; IsPreorder; IsPartialOrder; IsTotalOrder) public

module Algebra where
  open import Algebra.Definitions using (Idempotent) public

module PropositionalEq where
  open import Relation.Binary.PropositionalEquality using (_≡_; refl; J; cong; cong₂; subst; subst₂)
    renaming (sym to ≡-sym; trans to ≡-trans; isEquivalence to ≡-isEquivalence) public
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
      → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

  cong₄ : ∀ {A B C D E : Set} (f : A → B → C → D → E) {a₁ a₂ : A} {b₁ b₂ : B} {c₁ c₂ : C} {d₁ d₂ : D}
      → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → d₁ ≡ d₂ → f a₁ b₁ c₁ d₁ ≡ f a₂ b₂ c₂ d₂
  cong₄ f refl refl refl refl = refl

module ≡-Reasoning where
  open import Relation.Binary.PropositionalEquality.Properties
  open ≡-Reasoning public 

module Product where
  open import Data.Product using (_×_; _,_; Σ-syntax; ∃!; proj₁; proj₂; swap; uncurry) public

  proj₁₂ : ∀ { A B C D : Set } → A × B → C × D → A × D
  proj₁₂ ( a , _ ) ( _ , d ) = a , d

module Optional where
  open import Data.Maybe using (Maybe; just; nothing) public
  open import Data.Maybe.Properties using (just-injective) public

module Sum where
  open import Data.Sum using (_⊎_; inj₁; inj₂) renaming (map to ⊎-map) public

module Nat where
  open import Data.Nat using (ℕ; suc; zero; _+_; _∸_; _≤_; z≤n; s≤s; _<′_; <′-base; <′-step)
    renaming (_⊔_ to _⊔ₙ_) public
  open import Data.Nat.Properties using (+-suc; +-identityʳ; m+n∸n≡m; m∸n+n≡m) public
  open import Data.Nat.Properties using (⊔-idem; ≤-refl; 1+n≰n; m≤n⇒m≤1+n; m≤m⊔n; m≤n⊔m) public
  open import Relation.Binary.PropositionalEquality using (_≡_; refl)

  suc-+ : ∀ m n → suc m + n ≡ suc (m + n)
  suc-+ m    zero = refl
  suc-+ m (suc n) = refl

module Empty where
  open import Data.Empty using (⊥) public

module Unit where
  open import Data.Unit using (⊤; tt) public

module Function where
  open import Function.Base using (id) public

module FunComp where
  open import Function.Base using (_∘_) public

module Level where
  open import Agda.Primitive using (_⊔_; lsuc ; lzero) public
  open import Level using (Level; 0ℓ) public

open Nat public


module Finite where
  open import Data.Fin using (Fin; zero; suc; _≟_) public
  open import Relation.Nullary using (yes; no) public
