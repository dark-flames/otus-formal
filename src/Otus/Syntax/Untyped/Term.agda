{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Untyped.Term where

open import Otus.Utils
open import Otus.Syntax.Untyped.Universe

open Nat

infixl 9 _◀_
infixl 8 _∘_
infixl 11 _∙[_]_
infixl 10 _[_]ₑ

-- There are two kinds of context entry and three sorts of terms.
-- The extra sort cmp is absent from contexts and substitutions.
data Stage : Set where
  𝕠 𝕞 : Stage

data Sort : Set where
  bindable : Stage → Sort
  cmp : Sort

pattern obj = bindable 𝕠
pattern val = bindable 𝕞

-- Exactly two possible Π signatures. Keeping the witness on the
-- constructors lets one proof cover both without a cross-stage Π.
data Arrow : Stage → Sort → Set where
  object : Arrow 𝕠 obj
  computation : Arrow 𝕞 cmp

data Substitution : Set
data Tm : Sort → Set

Obj Val Comp : Set
Obj = Tm obj
Val = Tm val
Comp = Tm cmp

Entry : Stage → Set
Entry ι = Tm (bindable ι)

Src : ∀ {ι s} → Arrow ι s → Set
Src {ι} π = Entry ι

Dst : ∀ {ι s} → Arrow ι s → Set
Dst {s = s} π = Tm s

data Tm where
  Var   : ∀ {ι} → ℕ → Entry ι
  Univ  : ∀ {s} → Universe → Tm s
  _[_]ₑ : ∀ {s} → Tm s → Substitution → Tm s

  Sig₀   : ∀ {ι} → Entry ι
  Sig₁   : ∀ {ι} → Entry ι → Entry ι
  Sigma  : ∀ {ι} → Entry ι → Entry ι → Entry ι
  Tuple₀ : ∀ {ι} → Entry ι
  Tuple₁ : ∀ {ι} → Entry ι → Entry ι
  Pair   : ∀ {ι} → Entry ι → Entry ι → Entry ι
  Fst Snd : ∀ {ι} → Entry ι → Entry ι

  Pi    : ∀ {ι s} → Arrow ι s → Entry ι → Tm s → Tm s
  Lam   : ∀ {ι s} → Arrow ι s → Tm s → Tm s
  _∙[_]_ : ∀ {ι s} → Tm s → Arrow ι s → Entry ι → Tm s

  Id     : Obj → Obj → Obj → Obj
  Refl   : Obj
  J      : Obj → Obj → Obj → Obj → Obj → Obj → Obj

  -- The motive binds the predecessor. The step also binds its
  -- induction hypothesis. Both bindings live at the object stage.
  Nat     : Obj
  Zero    : Obj
  Succ    : Obj → Obj
  NatElim : Obj → Obj → Obj → Obj → Obj

  LiftT  : Obj → Val
  Quote  : Obj → Val
  Splice : Obj → Comp → Obj  -- target type and single-result generator

  U     : Comp → Val
  Thunk : Comp → Val
  Force : Val → Comp

  -- The tag counts fields after the first. Bind carries X and
  -- a continuation, so that its type survives an outer application.
  Free : ℕ → Val → Comp
  Ret  : ℕ → Val → Comp
  Bind : ℕ → Val → Comp → Comp → Comp → Comp

data Substitution where
    drop : ℕ → Substitution
    _◀_  : ∀ {ι} → Substitution → Entry ι → Substitution
    _∘_  : Substitution → Substitution → Substitution

idₛ : Substitution
idₛ = drop 0

lift : Stage → Substitution → Substitution
lift ι γ = (γ ∘ drop 1) ◀ Var {ι} 0

liftAt : ∀ {ι} → Entry ι → Substitution → Substitution
liftAt {ι} _ = lift ι

varAt : ∀ {ι} → Entry ι → ℕ → Entry ι
varAt _ = Var

Uo : Universe → Obj
Uo = Univ

Uv : Universe → Val
Uv = Univ

Uc : Universe → Comp
Uc = Univ

Cont : Val → Comp → Comp
Cont A X = Pi computation A (X [ drop 1 ]ₑ)

paths : Obj → Obj → Obj
paths A a = Id (A [ drop 1 ]ₑ) (a [ drop 1 ]ₑ) (Var 0)

Motive : Obj → Obj → Universe → Obj
Motive A a j = Pi object A (Pi object (paths A a) (Univ j))
