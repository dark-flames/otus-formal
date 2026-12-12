{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Bridge where

open import Otus.Utils
open import Otus.TwoLevel.Syntax

-- A single code contains an object record, even for zero or one
-- fields. All three judgements use the same ambient context.
Lift : Tele 𝕠 → Val
Lift Θ = LiftT (Sig Θ)

private
  variable
    Γ Δ : Context
    Θ Ω : Tele 𝕠
    i : Universe
    r s : Obj
    a b : Val
    γ : Substitution

LiftForm : Γ ⊢ₜ Θ ∈ᵤ i → Γ ⊢ Lift Θ ∈ᵤ i
LiftForm t = TmLiftT (TmSig t)

QuoteIntro : Γ ⊢ r ∷ Sig Θ → Γ ⊢ Quote r ∷ Lift Θ
QuoteIntro = TmQuote

SpliceElim : Γ ⊢ₜ Θ ∈ᵤ i → Γ ⊢ a ∷ Lift Θ → Γ ⊢ Splice a ∷ Sig Θ
SpliceElim t = TmSplice (tySig t)

SpliceBeta : Γ ⊢ r ∷ Sig Θ → Γ ⊢ Splice (Quote r) ≡ⱼ r ∷ Sig Θ
SpliceBeta = TmEqSpliceBeta

LiftCong : TeleEq Γ Θ Ω → Γ ⊢ Lift Θ ≡ⱼ Lift Ω
LiftCong e with sigCong e
... | tyEqJdg _ h = tyEqRussel (TmEqLiftT h)

QuoteCong : Γ ⊢ r ≡ⱼ s ∷ Sig Θ → Γ ⊢ Quote r ≡ⱼ Quote s ∷ Lift Θ
QuoteCong = TmEqQuote

SpliceCong : Γ ⊢ₜ Θ ∈ᵤ i → Γ ⊢ a ≡ⱼ b ∷ Lift Θ → Γ ⊢ Splice a ≡ⱼ Splice b ∷ Sig Θ
SpliceCong t = TmEqSplice (tySig t)

LiftSubst : Δ ⊢ₜ Θ ∈ᵤ i → Γ ⊢ γ ⇒ Δ → Γ ⊢ Lift Θ [ γ ]ₑ ≡ⱼ Lift (Θ [ γ ]ₜ) ∈ᵤ i
LiftSubst t g = TmEqTrans (TmEqLiftTSubst (TmSig t) g) (TmEqLiftT (TmEqSigSubst t g))

QuoteSubst : Δ ⊢ₜ Θ ∈ᵤ i → Δ ⊢ r ∷ Sig Θ → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Quote r [ γ ]ₑ ≡ⱼ Quote (r [ γ ]ₑ) ∷ Lift (Θ [ γ ]ₜ)
QuoteSubst t p g = TmEqConv (TmEqQuoteSubst p g) (tyEqRussel (LiftSubst t g))

SpliceSubst : Δ ⊢ₜ Θ ∈ᵤ i → Δ ⊢ a ∷ Lift Θ → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Splice a [ γ ]ₑ ≡ⱼ Splice (a [ γ ]ₑ) ∷ Sig (Θ [ γ ]ₜ)
SpliceSubst t a g = TmEqConv (TmEqSpliceSubst (tySig t) a g) (tyEqRussel (TmEqSigSubst t g))
