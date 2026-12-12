{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Inversion.Type where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Inversion.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Inversion.Term

open Product

private
  variable
    π : Arrow _ _
    Γ : Context
    A B : Tm _

piTyInversion : Γ ⊢ Pi π A B → Γ ⊢ A × Γ ◁ A ⊢ B
piTyInversion (tyJdg u Γ⊢PiAB∈u) = piTmInversion Γ⊢PiAB∈u

sigmaTyInversion : Γ ⊢ Sigma A B → Γ ⊢ A × Γ ◁ A ⊢ B
sigmaTyInversion (tyJdg _ p) = sigmaTmInversion p

sig₁TyInversion : Γ ⊢ Sig₁ A → Γ ⊢ A
sig₁TyInversion (tyJdg _ p) = sig₁TmInversion p

uTyInversion : Γ ⊢ U B → Γ ⊢ B
uTyInversion (tyJdg _ p) = uTmInversion p

freeTyInversion : ∀ {n} → Γ ⊢ Free n A → Γ ⊢ A
freeTyInversion (tyJdg _ p) = freeTmInversion p

liftTyInversion : Γ ⊢ LiftT A → Γ ⊢ A
liftTyInversion (tyJdg _ p) = liftTmInversion p

idTyInversion : ∀ {a b} → Γ ⊢ Id A a b → (Γ ⊢ A) × (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ A)
idTyInversion (tyJdg _ p) = idTmInversion p
