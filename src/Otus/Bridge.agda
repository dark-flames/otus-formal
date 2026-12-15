{-# OPTIONS --without-K --safe #-}
module Otus.Bridge where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Computation using (F; Return)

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
    a : Val
    t t′ : Comp
    γ : Substitution

LiftForm : Γ ⊢ₜ Θ ∈ᵤ i → Γ ⊢ Lift Θ ∈ᵤ i
LiftForm t = TmLiftT (TmSig t)

QuoteIntro : Γ ⊢ r ∷ Sig Θ → Γ ⊢ Quote r ∷ Lift Θ
QuoteIntro = TmQuote

-- Exactly one code result, regardless of the number of object fields.
-- The annotated kernel records the target for readback of stuck splices.
SpliceElim : Γ ⊢ₜ Θ ∈ᵤ i → Γ ⊢ t ∷ F (Lift Θ) εₜ → Γ ⊢ Splice (Sig Θ) t ∷ Sig Θ
SpliceElim d = TmSplice (tySig d)

SpliceBeta : Γ ⊢ r ∷ Sig Θ → Γ ⊢ Splice (Sig Θ) (Return (Quote r) εᵣ) ≡ⱼ r ∷ Sig Θ
SpliceBeta = TmEqSpliceBeta

-- Both value forms elaborate to the same computation eliminator.
SpliceVal SpliceThunk : Tele 𝕠 → Val → Obj
SpliceVal Θ a = Splice (Sig Θ) (Return a εᵣ)
SpliceThunk Θ a = Splice (Sig Θ) (Force a)

TmSpliceVal : Γ ⊢ₜ Θ ∈ᵤ i → Γ ⊢ a ∷ Lift Θ → Γ ⊢ SpliceVal Θ a ∷ Sig Θ
TmSpliceVal d a = SpliceElim d (TmRet a)

TmSpliceThunk : Γ ⊢ₜ Θ ∈ᵤ i → Γ ⊢ a ∷ U (F (Lift Θ) εₜ) → Γ ⊢ SpliceThunk Θ a ∷ Sig Θ
TmSpliceThunk d a = SpliceElim d (TmForce (tyFree (tyLiftT (tySig d))) a)

LiftCong : TeleEq Γ Θ Ω → Γ ⊢ Lift Θ ≡ⱼ Lift Ω
LiftCong e = tyEqLiftT (sigCong e)

QuoteCong : Γ ⊢ r ≡ⱼ s ∷ Sig Θ → Γ ⊢ Quote r ≡ⱼ Quote s ∷ Lift Θ
QuoteCong = TmEqQuote

SpliceCong : TeleEq Γ Θ Ω → Γ ⊢ t ≡ⱼ t′ ∷ F (Lift Θ) εₜ →
  Γ ⊢ Splice (Sig Θ) t ≡ⱼ Splice (Sig Ω) t′ ∷ Sig Θ
SpliceCong e = TmEqSplice (sigCong e)

-- At t = Return a εᵣ this recovers SpliceVal. At t = Force a it
-- shows that η-expanding a thunk leaves its splice unchanged.
SpliceThunkBeta : Γ ⊢ₜ Θ ∈ᵤ i → Γ ⊢ t ∷ F (Lift Θ) εₜ →
  Γ ⊢ SpliceThunk Θ (Thunk t) ≡ⱼ Splice (Sig Θ) t ∷ Sig Θ
SpliceThunkBeta d t = SpliceCong (teleRefl d) (TmEqForceBeta t)

LiftSubst : Δ ⊢ₜ Θ ∈ᵤ i → Γ ⊢ γ ⇒ Δ → Γ ⊢ Lift Θ [ γ ]ₑ ≡ⱼ Lift (Θ [ γ ]ₜ) ∈ᵤ i
LiftSubst t g = TmEqTrans (TmEqLiftTSubst (TmSig t) g) (TmEqLiftT (TmEqSigSubst t g))

QuoteSubst : Δ ⊢ₜ Θ ∈ᵤ i → Δ ⊢ r ∷ Sig Θ → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Quote r [ γ ]ₑ ≡ⱼ Quote (r [ γ ]ₑ) ∷ Lift (Θ [ γ ]ₜ)
QuoteSubst t p g = TmEqConv (TmEqQuoteSubst p g) (tyEqRussel (LiftSubst t g))

SpliceSubst : Δ ⊢ₜ Θ ∈ᵤ i → Δ ⊢ t ∷ F (Lift Θ) εₜ → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Splice (Sig Θ) t [ γ ]ₑ ≡ⱼ Splice (Sig (Θ [ γ ]ₜ)) (t [ γ ]ₑ) ∷ Sig (Θ [ γ ]ₜ)
SpliceSubst d t g = let
    A = tySig d
    eq = tyEqRussel (TmEqSigSubst d g)
    t′ = TmTyConv (TmSubst t g) (tyEqSpliceInputSubst A g)
    push = TmEqSpliceSubst A t g
  in TmEqConv (TmEqTrans push (TmEqSplice eq (tmEqRefl t′))) eq
