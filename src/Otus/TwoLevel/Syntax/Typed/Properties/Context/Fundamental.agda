{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Context.Fundamental where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Utils
open import Otus.TwoLevel.Syntax.Typed.Properties.Context.Base

open import Otus.TwoLevel.Syntax.Typed.Presupposition.Fund
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Erase
open import Otus.TwoLevel.Syntax.Typed.Properties.Presupposition using (tyEqSym; tyEqTrans)
import Otus.TwoLevel.Syntax.Typed.Presupposition.Stability as P

open Product
open Function

private
  variable
    x : ℕ
    Γ Δ Ξ  : Context
    γ γ₁ γ₂ δ : Substitution
    a b A B : Tm _

---- Theorems
ctxConvFundamental : ⊢ Γ ≡ⱼ Δ → ⊢ Γ ≃ Δ
weakenCtxConv : ⊢ Γ ≃ Δ → ⊢ Γ ≡ⱼ Δ
weakenCtxConv' : ⊢ Γ ≃ Δ → ⊢ Δ ≡ⱼ Γ

ctxConvRefl : ⊢ Γ → ⊢ Γ ≃ Γ
ctxConvSym : ⊢ Γ ≃ Δ → ⊢ Δ ≃ Γ
ctxConvTrans : ⊢ Γ ≃ Δ → ⊢ Δ ≃ Ξ → ⊢ Γ ≃ Ξ

ctxConvWf : ⊢ Γ ≃ Δ → ⊢ Γ × ⊢ Δ

tyCtxConv : ⊢ Γ ≃ Δ → Γ ⊢ A → Δ ⊢ A
tmCtxConv : ⊢ Γ ≃ Δ → Γ ⊢ a ∷ A → Δ ⊢ a ∷ A
sbCtxConv : ⊢ Γ ≃ Δ → Γ ⊢ δ ⇒ Ξ → Δ ⊢ δ ⇒ Ξ
tyEqCtxConv : ⊢ Γ ≃ Δ → Γ ⊢ A ≡ⱼ B → Δ ⊢ A ≡ⱼ B
tmEqCtxConv : ⊢ Γ ≃ Δ → Γ ⊢ a ≡ⱼ b ∷ A → Δ ⊢ a ≡ⱼ b ∷ A
sbEqCtxConv : ⊢ Γ ≃ Δ → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Ξ → Δ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Ξ

ctxEqCtxConvₗ : ⊢ Γ ≃ Δ → ⊢ Γ ≡ⱼ Ξ → ⊢ Δ ≡ⱼ Ξ
ctxEqCtxConvᵣ : ⊢ Γ ≃ Δ → ⊢ Ξ ≡ⱼ Γ → ⊢ Ξ ≡ⱼ Δ

-- ⊢ Γ → ⊢ Γ ≃ Γ
ctxConvRefl (CEmp) = CConvEmpty
ctxConvRefl (CExt ⊢Γ Γ⊢A) = let ⊢Γ≡Γ = ctxConvRefl ⊢Γ
  in ctxConvExtRefl ⊢Γ≡Γ Γ⊢A Γ⊢A

-- ctxConvSym : ⊢ Γ ≃ Δ → ⊢ Δ ≃ Γ
ctxConvSym eq with eq
...| CConvEmpty = CConvEmpty
...| CConvExt ⊢Γ≃Δ Γ⊢A Γ⊢B Γ⊢A≡B Δ⊢A Δ⊢B Δ⊢A≡B =
  CConvExt (ctxConvSym ⊢Γ≃Δ) Δ⊢B Δ⊢A (tyEqSym Δ⊢A≡B) Γ⊢B Γ⊢A (tyEqSym Γ⊢A≡B)

-- ctxConvWf : ⊢ Γ ≃ Δ → ⊢ Γ × ⊢ Δ
ctxConvWf CConvEmpty = CEmp , CEmp
ctxConvWf (CConvExt ⊢Γ≃Δ Γ⊢A Γ⊢B Γ⊢A≡B Δ⊢A Δ⊢B Δ⊢A≡B) = let
    ⊢Γ , ⊢Δ = ctxConvWf ⊢Γ≃Δ
  in CExt ⊢Γ Γ⊢A , CExt ⊢Δ Δ⊢B

-- weakenCtxConv : ⊢ Γ ≃ Δ → ⊢ Γ ≡ⱼ Δ
weakenCtxConv CConvEmpty = CEqRefl CEmp
weakenCtxConv (CConvExt ⊢Γ≃Δ Γ⊢A Γ⊢B Γ⊢A≡B Δ⊢A Δ⊢B Δ⊢A≡B) = CEqExt (weakenCtxConv ⊢Γ≃Δ) Γ⊢A Γ⊢B Γ⊢A≡B

-- weakenCtxConv' : ⊢ Γ ≃ Δ → ⊢ Δ ≡ⱼ Γ
weakenCtxConv' CConvEmpty = CEqRefl CEmp
weakenCtxConv' (CConvExt ⊢Γ≃Δ Γ⊢A Γ⊢B Γ⊢A≡B Δ⊢A Δ⊢B Δ⊢A≡B) = CEqExt (weakenCtxConv' ⊢Γ≃Δ) Δ⊢B Δ⊢A (tyEqSym Δ⊢A≡B)

tyCtxConv eq p = tyErase (P.tyStability (ctxEqFund (weakenCtxConv eq)) (tyFund p))
tmCtxConv eq p = tmErase (P.tmStability (ctxEqFund (weakenCtxConv eq)) (tmFund p))
sbCtxConv eq p = sbErase (P.sbStability (ctxEqFund (weakenCtxConv eq)) (sbFund p))
tyEqCtxConv eq p = tyEqErase (P.tyEqStability (ctxEqFund (weakenCtxConv eq)) (tyEqFund p))
tmEqCtxConv eq p = tmEqErase (P.tmEqStability (ctxEqFund (weakenCtxConv eq)) (tmEqFund p))
sbEqCtxConv eq p = sbEqErase (P.sbEqStability (ctxEqFund (weakenCtxConv eq)) (sbEqFund p))

-- ctxConvFundamental : ⊢ Γ ≡ⱼ Δ → ⊢ Γ ≃ Δ
ctxConvFundamental (CEqRefl ⊢Γ) = ctxConvRefl ⊢Γ
ctxConvFundamental (CEqExt ⊢Γ≡Δ Γ⊢A Γ⊢B Γ⊢A≡B) = let
    ⊢Γ≃Δ = ctxConvFundamental ⊢Γ≡Δ
    Δ⊢A = tyCtxConv ⊢Γ≃Δ Γ⊢A
    Δ⊢B = tyCtxConv ⊢Γ≃Δ Γ⊢B
    Δ⊢A≡B = tyEqCtxConv  ⊢Γ≃Δ Γ⊢A≡B
  in CConvExt ⊢Γ≃Δ Γ⊢A Γ⊢B Γ⊢A≡B Δ⊢A Δ⊢B Δ⊢A≡B

-- ctxConvTrans : ⊢ Γ ≃ Δ → ⊢ Δ ≃ Ξ → ⊢ Γ ≃ Ξ
ctxConvTrans (CConvEmpty) ⊢ε≃Ξ = ⊢ε≃Ξ
ctxConvTrans (CConvExt ⊢Γ≃Δ Γ⊢A Γ⊢B Γ⊢A≡B Δ⊢A Δ⊢B Δ⊢A≡B) (CConvExt ⊢Δ≃Ξ _ Δ⊢C Δ⊢B≡C Ξ⊢B Ξ⊢C Ξ⊢B≡C) = let
    ⊢Γ≃Ξ = ctxConvTrans ⊢Γ≃Δ ⊢Δ≃Ξ
    Γ⊢C = tyCtxConv (ctxConvSym ⊢Γ≃Δ) Δ⊢C
    Ξ⊢A = tyCtxConv ⊢Δ≃Ξ Δ⊢A
    Δ⊢A≡C = tyEqTrans Δ⊢A≡B Δ⊢B≡C
    Γ⊢A≡C = tyEqCtxConv (ctxConvSym ⊢Γ≃Δ) Δ⊢A≡C
    Ξ⊢A≡C = tyEqCtxConv ⊢Δ≃Ξ Δ⊢A≡C
  in CConvExt ⊢Γ≃Ξ Γ⊢A Γ⊢C Γ⊢A≡C Ξ⊢A Ξ⊢C Ξ⊢A≡C

-- ctxEqCtxConvₗ : ⊢ Γ ≃ Δ → ⊢ Γ ≡ⱼ Ξ → ⊢ Δ ≡ⱼ Ξ
ctxEqCtxConvₗ ⊢Γ≃Δ ⊢Γ≡Ξ = let ⊢Γ≃Ξ = ctxConvFundamental ⊢Γ≡Ξ
  in weakenCtxConv (ctxConvTrans (ctxConvSym ⊢Γ≃Δ) ⊢Γ≃Ξ)

-- ctxEqCtxConvᵣ : ⊢ Γ ≃ Δ → ⊢ Ξ ≡ⱼ Γ → ⊢ Ξ ≡ⱼ Δ
ctxEqCtxConvᵣ ⊢Γ≃Δ ⊢Ξ≡Γ = let ⊢Ξ≃Γ = ctxConvFundamental ⊢Ξ≡Γ
  in weakenCtxConv (ctxConvTrans ⊢Ξ≃Γ ⊢Γ≃Δ)
