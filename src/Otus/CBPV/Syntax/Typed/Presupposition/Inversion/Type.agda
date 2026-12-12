{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Syntax.Typed.Presupposition.Inversion.Type where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped
open import Otus.CBPV.Syntax.Typed.Presupposition.Base
open import Otus.CBPV.Syntax.Typed.Presupposition.Stability
open import Otus.CBPV.Syntax.Typed.Presupposition.WfCtx
open import Otus.CBPV.Syntax.Typed.Presupposition.Utils
open import Otus.CBPV.Syntax.Typed.Presupposition.Inversion.Base
open import Otus.CBPV.Syntax.Typed.Presupposition.Inversion.Term

open Product

private
  variable
    Γ : Context
    A B : Tm _

piTyInversion : Γ ⊢ Pi A B → Γ ⊢ A × Γ ◁ A ⊢ B
piTyInversion (tyJdg u Γ⊢PiAB∈u) = piTmInversion Γ⊢PiAB∈u

uTyInversion : Γ ⊢ U B → Γ ⊢ B
uTyInversion (tyJdg _ p) = uTmInversion p

freeTyInversion : ∀ {n} → Γ ⊢ Free n A → Γ ⊢ A
freeTyInversion (tyJdg _ p) = freeTmInversion p
