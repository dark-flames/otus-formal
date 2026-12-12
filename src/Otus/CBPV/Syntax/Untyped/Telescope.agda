{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Syntax.Untyped.Telescope where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped.Context
open import Otus.CBPV.Syntax.Untyped.Term

infixr 7 _▷_ _▹_
infixl 8 _◁ₜ_
infixl 9 _◀ᵣ_
infixl 10 _[_]ₜ _[_]ᵣ

-- Telescopes and records are lists in the metatheory. Sig and Tuple
-- embed them as values. Computation also uses them as binder lists.
data Tele : Set where
  εₜ : Tele
  _▷_ : Val → Tele → Tele

data Rec : Set where
  εᵣ : Rec
  _▹_ : Val → Rec → Rec

_◁ₜ_ : Context → Tele → Context
Γ ◁ₜ εₜ = Γ
Γ ◁ₜ (A ▷ Θ) = (Γ ◁ A) ◁ₜ Θ

_◀ᵣ_ : Substitution → Rec → Substitution
γ ◀ᵣ εᵣ = γ
γ ◀ᵣ (a ▹ xs) = (γ ◀ a) ◀ᵣ xs

_[_]ₜ : Tele → Substitution → Tele
εₜ [ γ ]ₜ = εₜ
(A ▷ Θ) [ γ ]ₜ = A [ γ ]ₑ ▷ Θ [ lift γ ]ₜ

_[_]ᵣ : Rec → Substitution → Rec
εᵣ [ γ ]ᵣ = εᵣ
(a ▹ xs) [ γ ]ᵣ = a [ γ ]ₑ ▹ xs [ γ ]ᵣ

-- Stop at the last *field*. A terminal empty component would add
-- spurious data because inhabitants of Sig₀ are not all equal.
Sig : Tele → Val
Sig εₜ = Sig₀
Sig (A ▷ εₜ) = Sig₁ A
Sig (A ▷ B ▷ Θ) = Sigma A (Sig (B ▷ Θ))

Tuple : Rec → Val
Tuple εᵣ = Tuple₀
Tuple (a ▹ εᵣ) = Tuple₁ a
Tuple (a ▹ b ▹ xs) = Pair a (Tuple (b ▹ xs))

-- dropFields r k skips the first k fields. Tail r k also skips
-- the field with index k. Iteration fuses nested slices.
dropFields : Val → ℕ → Val
dropFields r zero = r
dropFields r (suc k) = Snd (dropFields r k)

Proj Tail : Val → ℕ → Val
Proj r k = Fst (dropFields r k)
Tail r k = Snd (dropFields r k)

prefix : Val → ℕ → Substitution
prefix r zero = idₛ
prefix r (suc k) = prefix r k ◀ Proj r k

projections : Val → ℕ → Tele → Rec
projections r k εₜ = εᵣ
projections r k (A ▷ Θ) = Proj r k ▹ projections r (suc k) Θ

-- A path into a telescope. At k the remaining telescope must be
-- nonempty to project a field or to start a slice after it.
data Suffix (Θ : Tele) : ℕ → Tele → Set where
  suffixHere : Suffix Θ 0 Θ
  suffixStep : ∀ {k A Ω} → Suffix Θ k (A ▷ Ω) → Suffix Θ (suc k) Ω

-- The corresponding path into a literal records the substitution
-- by the preceding fields, in their original order.
data RecSuffix (xs : Rec) : ℕ → Substitution → Rec → Set where
  rstart : RecSuffix xs 0 idₛ xs
  rnext : ∀ {k γ a ys} → RecSuffix xs k γ (a ▹ ys) → RecSuffix xs (suc k) (γ ◀ a) ys
