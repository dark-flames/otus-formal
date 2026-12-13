{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Untyped.Telescope where

open import Otus.Utils
open import Otus.Syntax.Untyped.Context
open import Otus.Syntax.Untyped.Term

infixr 7 _▷_ _▹_
infixl 8 _◁ₜ_
infixl 9 _◀ᵣ_
infixl 10 _[_]ₜ _[_]ᵣ

-- Telescopes and records are lists in the metatheory. Sig and Tuple
-- embed them at their own stage. Computations bind meta telescopes.
data Tele (ι : Stage) : Set where
  εₜ : Tele ι
  _▷_ : Entry ι → Tele ι → Tele ι

data Rec (ι : Stage) : Set where
  εᵣ : Rec ι
  _▹_ : Entry ι → Rec ι → Rec ι

private variable ι : Stage

_◁ₜ_ : Context → Tele ι → Context
Γ ◁ₜ εₜ = Γ
Γ ◁ₜ (A ▷ Θ) = (Γ ◁ A) ◁ₜ Θ

_◀ᵣ_ : Substitution → Rec ι → Substitution
γ ◀ᵣ εᵣ = γ
γ ◀ᵣ (a ▹ xs) = (γ ◀ a) ◀ᵣ xs

_[_]ₜ : Tele ι → Substitution → Tele ι
εₜ [ γ ]ₜ = εₜ
(A ▷ Θ) [ γ ]ₜ = A [ γ ]ₑ ▷ Θ [ liftAt A γ ]ₜ

liftₜ : Tele ι → Substitution → Substitution
liftₜ εₜ γ = γ
liftₜ (A ▷ Θ) γ = liftₜ Θ (liftAt A γ)

_[_]ᵣ : Rec ι → Substitution → Rec ι
εᵣ [ γ ]ᵣ = εᵣ
(a ▹ xs) [ γ ]ᵣ = a [ γ ]ₑ ▹ xs [ γ ]ᵣ

-- Stop at the last *field*. A terminal empty component would add
-- spurious data because inhabitants of Sig₀ are not all equal.
Sig : Tele ι → Entry ι
Sig εₜ = Sig₀
Sig (A ▷ εₜ) = Sig₁ A
Sig (A ▷ B ▷ Θ) = Sigma A (Sig (B ▷ Θ))

Tuple : Rec ι → Entry ι
Tuple εᵣ = Tuple₀
Tuple (a ▹ εᵣ) = Tuple₁ a
Tuple (a ▹ b ▹ xs) = Pair a (Tuple (b ▹ xs))

-- dropFields r k skips the first k fields. Tail r k also skips
-- the field with index k. Iteration fuses nested slices.
dropFields : Entry ι → ℕ → Entry ι
dropFields r zero = r
dropFields r (suc k) = Snd (dropFields r k)

Proj Tail : Entry ι → ℕ → Entry ι
Proj r k = Fst (dropFields r k)
Tail r k = Snd (dropFields r k)

prefix : Entry ι → ℕ → Substitution
prefix r zero = idₛ
prefix r (suc k) = prefix r k ◀ Proj r k

projections : Entry ι → ℕ → Tele ι → Rec ι
projections r k εₜ = εᵣ
projections r k (A ▷ Θ) = Proj r k ▹ projections r (suc k) Θ

-- A path into a telescope. At k the remaining telescope must be
-- nonempty to project a field or to start a slice after it.
data Suffix {ι : Stage} (Θ : Tele ι) : ℕ → Tele ι → Set where
  suffixHere : Suffix Θ 0 Θ
  suffixStep : ∀ {k A Ω} → Suffix Θ k (A ▷ Ω) → Suffix Θ (suc k) Ω

-- The corresponding path into a literal records the substitution
-- by the preceding fields, in their original order.
data RecSuffix {ι : Stage} (xs : Rec ι) : ℕ → Substitution → Rec ι → Set where
  rstart : RecSuffix xs 0 idₛ xs
  rnext : ∀ {k γ a ys} → RecSuffix xs k γ (a ▹ ys) → RecSuffix xs (suc k) (γ ◀ a) ys
