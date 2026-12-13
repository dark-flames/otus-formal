{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Presupposition.WfCtx where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Base
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Inversion.Base

open Product

private
  variable
    Γ Δ  : Context
    γ γ₁ γ₂ : Substitution
    A B : Tm _
    f a b c : Tm _

tyWfCtx : Γ ⊢ A → ⊢ Γ
tmWfCtx : Γ ⊢ a ∷ A → ⊢ Γ
sbWfCtx : Γ ⊢ γ ⇒ Δ → ⊢ Γ

tyEqWfCtx : Γ ⊢ A ≡ⱼ B → ⊢ Γ
tmEqWfCtx : Γ ⊢ a ≡ⱼ b ∷ A → ⊢ Γ
sbEqWfCtx : Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → ⊢ Γ

ctxEqWf : ⊢ Γ ≡ⱼ Δ → ⊢ Γ × ⊢ Δ

-- tyWfCtx : Γ ⊢ A → ⊢ Γ
tyWfCtx (tyJdg _ Γ⊢A∷Ul) = tmWfCtx Γ⊢A∷Ul

-- tmWfCtx : Γ ⊢ a ∷ A → ⊢ Γ
tmWfCtx tm with tm
...| TmVarᶻ Γ⊢A = CExt (tyWfCtx Γ⊢A) Γ⊢A
...| TmVarˢ Γ⊢VarX∷A Γ⊢B = CExt (tmWfCtx Γ⊢VarX∷A) Γ⊢B
...| TmPi Γ⊢A∷U _ = tmWfCtx Γ⊢A∷U
...| TmLam _ Γ◁A⊢b∷B = proj₁ (ctxExtInversion (tmWfCtx Γ◁A⊢b∷B))
...| TmApp _ Γ⊢a∷A = tmWfCtx Γ⊢a∷A
...| TmSig₀ Γ = Γ
...| TmTuple₀ Γ = Γ
...| TmId Γ⊢A _ _ = tmWfCtx Γ⊢A
...| TmRefl Γ⊢a = tmWfCtx Γ⊢a
...| TmJ A _ _ _ _ _ = tmWfCtx A
...| TmNat ⊢Γ = ⊢Γ
...| TmZero ⊢Γ = ⊢Γ
...| TmSucc Γ⊢a∷Nat = tmWfCtx Γ⊢a∷Nat
...| TmNatElim _ _ _ Γ⊢c∷ℕ = tmWfCtx Γ⊢c∷ℕ
...| TmLiftT p = tmWfCtx p
...| TmQuote p = tmWfCtx p
...| TmSplice p q = tyWfCtx p
...| TmU p = tmWfCtx p
...| TmThunk p = tmWfCtx p
...| TmForce p q = tyWfCtx p
...| TmFree p = tmWfCtx p
...| TmRet p = tmWfCtx p
...| TmBind p q r u = tyWfCtx p
...| TmSig₁ A = tmWfCtx A
...| TmTuple₁ a = tmWfCtx a
...| TmFst₁ A _ = tyWfCtx A
...| TmSnd₁ A _ = tyWfCtx A
...| TmSigma A _ = tmWfCtx A
...| TmPair A _ _ _ = tyWfCtx A
...| TmFst A _ _ = tyWfCtx A
...| TmSnd A _ _ = tyWfCtx A
...| TmSubst _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| TmUniv ⊢Γ = ⊢Γ
...| TmCum Γ⊢A∷Ul = tmWfCtx Γ⊢A∷Ul
...| TmTyConv Γ⊢a∷A _ = tmWfCtx Γ⊢a∷A

-- sbWfCtx : Γ ⊢ γ ⇒ Δ → ⊢ Γ
sbWfCtx sb with sb
...| SbId ⊢Γ = ⊢Γ
...| SbDropˢ Γ⇒Δ Γ⊢A = CExt (sbWfCtx Γ⇒Δ) Γ⊢A
...| SbExt Γ⇒Δ _ _ = sbWfCtx Γ⇒Δ
...| SbComp _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| SbConv Γ⇒Δ₁ _ = sbWfCtx Γ⇒Δ₁

-- tyEqWfCtx : Γ ⊢ A ≡ⱼ B → ⊢ Γ
tyEqWfCtx (tyEqJdg _ Γ⊢A≡B∷Ul) = tmEqWfCtx Γ⊢A≡B∷Ul

-- tmEqWfCtx : Γ ⊢ a ≡ⱼ b ∷ A → ⊢ Γ
tmEqWfCtx tm with tm
...| TmEqSym Γ⊢b≡a∷A = tmEqWfCtx Γ⊢b≡a∷A
...| TmEqTrans Γ⊢a≡b∷A _ = tmEqWfCtx Γ⊢a≡b∷A
...| TmEqLam _ Γ◁A⊢a≡b∷B = proj₁ (ctxExtInversion (tmEqWfCtx Γ◁A⊢a≡b∷B))
...| TmEqApp _ _ Γ⊢a≡b∷A = tmEqWfCtx Γ⊢a≡b∷A
...| TmEqPi _ Γ⊢A≡B∷U _ = tmEqWfCtx Γ⊢A≡B∷U
...| TmEqId A≡B _ _ = tmEqWfCtx A≡B
...| TmEqJ A _ _ _ _ _ = tmEqWfCtx A
...| TmEqSucc Γ⊢a≡b∷Nat = tmEqWfCtx Γ⊢a≡b∷Nat
...| TmEqNatElim _ _ _ _ Γ⊢c₁≡c₂∷Nat = tmEqWfCtx Γ⊢c₁≡c₂∷Nat
...| TmEqLiftT p = tmEqWfCtx p
...| TmEqQuote p = tmEqWfCtx p
...| TmEqSplice p q = tyWfCtx p
...| TmEqU p = tmEqWfCtx p
...| TmEqThunk p = tmEqWfCtx p
...| TmEqForce p q = tyWfCtx p
...| TmEqFree p = tmEqWfCtx p
...| TmEqRet p = tmEqWfCtx p
...| TmEqBind p q r u = tyEqWfCtx p
...| TmEqIdSubst _ _ _ Γ⊢γ = sbWfCtx Γ⊢γ
...| TmEqReflSubst _ Γ⊢γ = sbWfCtx Γ⊢γ
...| TmEqJSubst _ s = sbWfCtx s
...| TmEqNatSubst Γ⇒Δ = sbWfCtx Γ⇒Δ
...| TmEqZeroSubst Γ⇒Δ = sbWfCtx Γ⇒Δ
...| TmEqSuccSubst _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| TmEqNatElimSubst _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| TmEqLiftTSubst p q = sbWfCtx q
...| TmEqQuoteSubst p q = sbWfCtx q
...| TmEqSpliceSubst p q r = sbWfCtx r
...| TmEqThunkTySubst p q = sbWfCtx q
...| TmEqThunkSubst p q = sbWfCtx q
...| TmEqForceSubst p q r = sbWfCtx r
...| TmEqFreeSubst p q = sbWfCtx q
...| TmEqRetSubst p q = sbWfCtx q
...| TmEqBindSubst p q r u v = sbWfCtx v
...| TmEqIdBeta A _ _ _ = tmWfCtx A
...| TmEqNatElimZero _ Γ⊢a∷A _ = tmWfCtx Γ⊢a∷A
...| TmEqNatElimSucc _ Γ⊢a∷A _ _ = tmWfCtx Γ⊢a∷A
...| TmEqSpliceBeta p = tmWfCtx p
...| TmEqForceBeta p = tmWfCtx p
...| TmEqBindBeta p q r u = tyWfCtx p
...| TmEqUEta p q = tyWfCtx p
...| TmEqSig₁ A = tmEqWfCtx A
...| TmEqTuple₁ a = tmEqWfCtx a
...| TmEqFst₁ A _ = tyWfCtx A
...| TmEqSnd₁ A _ = tyWfCtx A
...| TmEqSigma A _ _ = tyWfCtx A
...| TmEqPair A _ _ _ = tyWfCtx A
...| TmEqFst A _ _ = tyWfCtx A
...| TmEqSnd A _ _ = tyWfCtx A
...| TmEqSubst _ Γ⊢γ₁≡γ₂⇒Δ = sbEqWfCtx Γ⊢γ₁≡γ₂⇒Δ
...| TmEqCum Γ⊢A≡B∷Ul = tmEqWfCtx Γ⊢A≡B∷Ul
...| TmEqConv Γ⊢a≡b∷A _ = tmEqWfCtx Γ⊢a≡b∷A
...| TmEqSubstId Γ⊢a∷A = tmWfCtx Γ⊢a∷A
...| TmEqSubstVarExt _ Γ⊢γ◀a⇒Δ = sbWfCtx Γ⊢γ◀a⇒Δ
...| TmEqSubstVarDrop _ Γ⊢dropX⇒Δ = sbWfCtx Γ⊢dropX⇒Δ
...| TmEqLamSubst _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| TmEqAppSubst _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| TmEqSig₀Subst g = sbWfCtx g
...| TmEqTuple₀Subst g = sbWfCtx g
...| TmEqSig₁Subst _ g = sbWfCtx g
...| TmEqTuple₁Subst _ g = sbWfCtx g
...| TmEqSigmaSubst _ _ g = sbWfCtx g
...| TmEqPairSubst _ _ _ _ g = sbWfCtx g
...| TmEqFst₁Subst _ _ g = sbWfCtx g
...| TmEqFstSubst _ _ _ g = sbWfCtx g
...| TmEqSnd₁Subst _ _ g = sbWfCtx g
...| TmEqSndSubst _ _ _ g = sbWfCtx g
...| TmEqSubstSubst _ _ Γ⊢γ⇒Δ = sbWfCtx Γ⊢γ⇒Δ
...| TmEqUSubst Γ⇒Δ = sbWfCtx Γ⇒Δ
...| TmEqPiSubst _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| TmEqPiBeta _ _ Γ⊢a∷A = tmWfCtx Γ⊢a∷A
...| TmEqFst₁Beta a = tmWfCtx a
...| TmEqSnd₁Beta a = tmWfCtx a
...| TmEqFstBeta A _ _ _ = tyWfCtx A
...| TmEqSndBeta A _ _ _ = tyWfCtx A
...| TmEqSig₁Eta A _ = tyWfCtx A
...| TmEqSigmaEta A _ _ = tyWfCtx A
...| TmEqPiEta Γ⊢f∷PiAB = tmWfCtx Γ⊢f∷PiAB

-- sbEqWfCtx : Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → ⊢ Γ
sbEqWfCtx eq with eq
...| SbEqSym Γ⊢γ₂≡γ₁⇒Δ = sbEqWfCtx Γ⊢γ₂≡γ₁⇒Δ
...| SbEqTrans Γ⊢γ₁≡γ₂⇒Δ _ = sbEqWfCtx Γ⊢γ₁≡γ₂⇒Δ
...| SbEqExt Γ⊢γ₁≡γ₂⇒Δ _ _ = sbEqWfCtx Γ⊢γ₁≡γ₂⇒Δ
...| SbEqComp _ Γ⇒Δ = sbEqWfCtx Γ⇒Δ
...| SbEqConv Γ⊢γ₁≡γ₂⇒Δ₁ _ = sbEqWfCtx Γ⊢γ₁≡γ₂⇒Δ₁
...| SbEqCompAssoc Ξ⇒Θ _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| SbEqIdₗ _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| SbEqIdᵣ _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| SbEqExtVar Γ⊢Var0∷A = tmWfCtx Γ⊢Var0∷A
...| SbEqDropExt _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| SbEqDropComp _ Γ⇒Δ = sbWfCtx Γ⇒Δ
...| SbEqExtComp _ Γ⇒Δ = sbWfCtx Γ⇒Δ

-- ctxEqWf : ⊢ Γ ≡ⱼ Δ → ⊢ Γ × ⊢ Δ
ctxEqWf CEqEmp = CEmp , CEmp
ctxEqWf (CEqExt ⊢Γ≡ⱼΔ Γ⊢A Γ⊢B Γ⊢A≡B Δ⊢A Δ⊢B Δ⊢A≡B) = let
    ⊢Γ , ⊢Δ = ctxEqWf ⊢Γ≡ⱼΔ
  in CExt ⊢Γ Γ⊢A , CExt ⊢Δ Δ⊢B
