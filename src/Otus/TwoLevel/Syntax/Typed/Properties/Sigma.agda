{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Sigma where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Presupposition
open import Otus.TwoLevel.Syntax.Typed.Properties.Utils
open import Otus.TwoLevel.Syntax.Typed.Properties.Subst

private
  variable
    ι : Stage
    Γ Δ : Context
    A B C D a b p : Tm _
    γ : Substitution

tySig₀ : ⊢ Γ → Γ ⊢ Sig₀ {ι}
tySig₀ Γ = tyRussel (TmSig₀ Γ)

tySig₁ : Γ ⊢ A → Γ ⊢ Sig₁ A
tySig₁ (tyJdg _ A) = tyRussel (TmSig₁ A)

tySigma : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ Sigma A B
tySigma (tyJdg _ A) (tyJdg _ B) = tyRussel (TmSigma A B)

tyEqSig₀Subst : Γ ⊢ γ ⇒ Δ → Γ ⊢ Sig₀ {ι} [ γ ]ₑ ≡ⱼ Sig₀
tyEqSig₀Subst g = tyEqRussel (TmEqSig₀Subst g)

tyEqSig₁Subst : Δ ⊢ A → Γ ⊢ γ ⇒ Δ → Γ ⊢ Sig₁ A [ γ ]ₑ ≡ⱼ Sig₁ (A [ γ ]ₑ)
tyEqSig₁Subst (tyJdg _ A) g = tyEqRussel (TmEqSig₁Subst A g)

tyEqSigmaSubst : Δ ⊢ A → Δ ◁ A ⊢ B → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Sigma A B [ γ ]ₑ ≡ⱼ Sigma (A [ γ ]ₑ) (B [ liftAt A γ ]ₑ)
tyEqSigmaSubst (tyJdg _ A) (tyJdg _ B) g = tyEqRussel (TmEqSigmaSubst A B g)

tyEqSigma : Γ ⊢ A → Γ ⊢ A ≡ⱼ C → Γ ◁ A ⊢ B ≡ⱼ D → Γ ⊢ Sigma A B ≡ⱼ Sigma C D
tyEqSigma A (tyEqJdg _ dom) (tyEqJdg _ cod) = tyEqRussel (TmEqSigma A dom cod)

fiberEq : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ a ∷ A → Γ ⊢ a ≡ⱼ b ∷ A →
  Γ ⊢ B [ idₛ ◀ a ]ₑ ≡ⱼ B [ idₛ ◀ b ]ₑ
fiberEq A B a eq = tyEqSubst₂ B (section A a) (sectionEq A eq)

-- The same square is used for dependent application and for the
-- second component of a pair.
fiberSubst : Γ ⊢ γ ⇒ Δ → Δ ⊢ A → Δ ◁ A ⊢ B → Δ ⊢ a ∷ A →
  Γ ⊢ B [ liftAt A γ ]ₑ [ idₛ ◀ a [ γ ]ₑ ]ₑ ≡ⱼ B [ idₛ ◀ a ]ₑ [ γ ]ₑ
fiberSubst g A B a = let
    l = liftSb g A
    s = section (tySubst A g) (TmSubst a g)
  in tyEqTrans (tyEqSubstSubst B l s)
       (tyEqTrans (tyEqSubst₂ B (SbComp l s) (liftSectionCommute g A a))
                  (tyEqSym (tyEqSubstSubst B (section A a) g)))

-- Although a free variable of Sig₀ has no η rule, a suffix after
-- the last field computes by projecting the nonempty η expansion.
lastTail : Γ ⊢ A → Γ ⊢ p ∷ Sig₁ A → Γ ⊢ Snd p ≡ⱼ Tuple₀ ∷ Sig₀
lastTail A p = TmEqTrans (TmEqSnd₁ A (TmEqSig₁Eta A p)) (TmEqSnd₁Beta (TmFst₁ A p))
