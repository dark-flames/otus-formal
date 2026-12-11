{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Typed.Properties.Inversion.Type where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Syntax.Typed.Base
open import Otus.Syntax.Typed.Properties.Inversion.Base
open import Otus.Syntax.Typed.Properties.Inversion.Term

open Product

private
  variable
    Γ : Context
    A B : Term

piTyInversion : Γ ⊢ Pi A B → Γ ⊢ A × Γ ◁ A ⊢ B
piTyInversion (tyJdg u Γ⊢PiAB∈u) = piTmInversion Γ⊢PiAB∈u
