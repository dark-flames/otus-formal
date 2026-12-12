{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Syntax.Typed.Properties.Inversion.Type where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped
open import Otus.CBPV.Syntax.Typed.Base
open import Otus.CBPV.Syntax.Typed.Properties.Inversion.Base
open import Otus.CBPV.Syntax.Typed.Properties.Inversion.Term

open Product

private
  variable
    Γ : Context
    A B : Tm _

piTyInversion : Γ ⊢ Pi A B → Γ ⊢ A × Γ ◁ A ⊢ B
piTyInversion (tyJdg u Γ⊢PiAB∈u) = piTmInversion Γ⊢PiAB∈u

sigmaTyInversion : Γ ⊢ Sigma A B → Γ ⊢ A × Γ ◁ A ⊢ B
sigmaTyInversion (tyJdg _ p) = sigmaTmInversion p

sig₁TyInversion : Γ ⊢ Sig₁ A → Γ ⊢ A
sig₁TyInversion (tyJdg _ p) = sig₁TmInversion p

uTyInversion : Γ ⊢ U B → Γ ⊢ B
uTyInversion (tyJdg _ p) = uTmInversion p

freeTyInversion : ∀ {n} → Γ ⊢ Free n A → Γ ⊢ A
freeTyInversion (tyJdg _ p) = freeTmInversion p
