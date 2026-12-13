{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Presupposition.Fund where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Base
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Inversion.Base
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Relation
open import Otus.TwoLevel.Syntax.Typed.Presupposition.WfCtx
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Utils
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Stability

import Otus.TwoLevel.Syntax.Typed.Base as T

open Product

private
  variable
    Γ Δ : Context
    A B : Tm _
    a b : Tm _
    γ γ₁ γ₂  : Substitution

ctxFund : T.⊢ Γ → ⊢ Γ
tyFund  : Γ T.⊢ A → Γ ⊢ A
tmFund  : Γ T.⊢ a ∷ A → Γ ⊢ a ∷ A
sbFund  : Γ T.⊢ γ ⇒ Δ → Γ ⊢ γ ⇒ Δ

tyEqFund  : Γ T.⊢ A ≡ⱼ B → Γ ⊢ A ≡ⱼ B
ctxEqFund : T.⊢ Γ ≡ⱼ Δ → ⊢ Γ ≡ⱼ Δ
tmEqFund  : Γ T.⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ≡ⱼ b ∷ A
sbEqFund  : Γ T.⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ

-- ctxFund : T.⊢ Γ → ⊢ Γ
ctxFund ctx with ctx
...| T.CEmp = CEmp
...| T.CExt ⊢Γ Γ⊢A = CExt (ctxFund ⊢Γ) (tyFund Γ⊢A)

-- tyFund  : Γ T.⊢ A → Γ ⊢ A
tyFund (T.tyJdg u Γ⊢A∈u) = tyJdg u (tmFund Γ⊢A∈u)

-- tmFund  : Γ T.⊢ a ∷ A → Γ ⊢ a ∷ A
tmFund tm with tm
...| T.TmVarᶻ Γ⊢A = TmVarᶻ (tyFund Γ⊢A)
...| T.TmVarˢ Γ⊢varX∷A Γ⊢B = TmVarˢ (tmFund Γ⊢varX∷A) (tyFund Γ⊢B)
...| T.TmPi Γ⊢A∈u₁ Γ◁A⊢B∈u₁ = TmPi (tmFund Γ⊢A∈u₁) (tmFund Γ◁A⊢B∈u₁)
-- The body is typed in Γ ◁ A. Inverting that context recovers the
-- domain premise required by the presuppositional lambda rule.
...| T.TmLam Γ◁A⊢b∷B = let
    Γ◁A⊢b∷B' = tmFund Γ◁A⊢b∷B
    ⊢Γ◁A = tmWfCtx Γ◁A⊢b∷B'
    _ , Γ⊢A = ctxExtInversion ⊢Γ◁A
  in TmLam Γ⊢A Γ◁A⊢b∷B'
...| T.TmApp Γ⊢f∷PiAB Γ⊢a∷A = TmApp (tmFund Γ⊢f∷PiAB) (tmFund Γ⊢a∷A)
...| T.TmSig₀ Γ = TmSig₀ (ctxFund Γ)
...| T.TmTuple₀ Γ = TmTuple₀ (ctxFund Γ)
...| T.TmId Γ⊢A Γ⊢a Γ⊢b = TmId (tmFund Γ⊢A) (tmFund Γ⊢a) (tmFund Γ⊢b)
...| T.TmRefl Γ⊢a = TmRefl (tmFund Γ⊢a)
...| T.TmJ A a b P d p =
  TmJ (tmFund A) (tmFund a) (tmFund b) (tmFund P) (tmFund d) (tmFund p)
...| T.TmNat ⊢Γ = TmNat (ctxFund ⊢Γ)
...| T.TmZero ⊢Γ = TmZero (ctxFund ⊢Γ)
...| T.TmSucc Γ⊢a∷ℕ = TmSucc (tmFund Γ⊢a∷ℕ)
...| T.TmNatElim Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] Γ⊢c∷ℕ =
  TmNatElim (tyFund Γ◁ℕ⊢A)
            (tmFund Γ⊢a∷A[id◀Z])
            (tmFund Γ◁ℕ◁A⊢b∷A[drop2◀SVar1])
            (tmFund Γ⊢c∷ℕ)
...| T.TmLiftT p = TmLiftT (tmFund p)
...| T.TmQuote p = TmQuote (tmFund p)
...| T.TmSplice p q = TmSplice (tyFund p) (tmFund q)
...| T.TmU p = TmU (tmFund p)
...| T.TmThunk p = TmThunk (tmFund p)
...| T.TmForce p q = TmForce (tyFund p) (tmFund q)
...| T.TmFree p = TmFree (tmFund p)
...| T.TmRet p = TmRet (tmFund p)
...| T.TmBind p q r u = TmBind (tyFund p) (tyFund q) (tmFund r) (tmFund u)
...| T.TmSig₁ A = TmSig₁ (tmFund A)
...| T.TmTuple₁ a = TmTuple₁ (tmFund a)
...| T.TmFst₁ A p = TmFst₁ (tyFund A) (tmFund p)
...| T.TmSnd₁ A p = TmSnd₁ (tyFund A) (tmFund p)
...| T.TmSigma A B = TmSigma (tmFund A) (tmFund B)
...| T.TmPair A B a b = TmPair (tyFund A) (tyFund B) (tmFund a) (tmFund b)
...| T.TmFst A B p = TmFst (tyFund A) (tyFund B) (tmFund p)
...| T.TmSnd A B p = TmSnd (tyFund A) (tyFund B) (tmFund p)
...| T.TmSubst Δ⊢a∷A Γ⊢γ⇒Δ = TmSubst (tmFund Δ⊢a∷A) (sbFund Γ⊢γ⇒Δ)
...| T.TmUniv ⊢Γ = TmUniv (ctxFund ⊢Γ)
...| T.TmCum Γ⊢A∈u = TmCum (tmFund Γ⊢A∈u)
...| T.TmTyConv Γ⊢a∷A Γ⊢A≡B = TmTyConv (tmFund Γ⊢a∷A) (tyEqFund Γ⊢A≡B)

-- sbFund  : Γ T.⊢ γ ⇒ Δ → Γ ⊢ γ ⇒ Δ
sbFund sb with sb
...| T.SbId ⊢Γ = SbId (ctxFund ⊢Γ)
...| T.SbDropˢ Γ⊢dropX⇒Δ Γ⊢A = SbDropˢ (sbFund Γ⊢dropX⇒Δ) (tyFund Γ⊢A)
...| T.SbExt Γ⊢γ⇒Δ Δ⊢A Γ⊢a∷Aγ = SbExt (sbFund Γ⊢γ⇒Δ) (tyFund Δ⊢A) (tmFund Γ⊢a∷Aγ)
...| T.SbComp Δ⊢δ⇒Ξ Γ⊢γ⇒Δ = SbComp (sbFund Δ⊢δ⇒Ξ) (sbFund Γ⊢γ⇒Δ)
...| T.SbConv Γ⊢γ⇒Δ₁ ⊢Δ₁≡Δ₂ = SbConv (sbFund Γ⊢γ⇒Δ₁) (ctxEqFund ⊢Δ₁≡Δ₂)

-- ctxEqFund : T.⊢ Γ ≡ⱼ Δ → ⊢ Γ ≡ⱼ Δ
ctxEqFund ctxEq with ctxEq
...| T.CEqRefl ⊢Γ = ctxEqRefl (ctxFund ⊢Γ)
...| T.CEqExt ⊢Γ≡Δ Γ⊢A Γ⊢B Γ⊢A≡B = CEqExt (ctxEqFund ⊢Γ≡Δ) (tyFund Γ⊢A) (tyFund Γ⊢B) (tyEqFund Γ⊢A≡B)
  (tyStability (ctxEqFund ⊢Γ≡Δ) (tyFund Γ⊢A)) (tyStability (ctxEqFund ⊢Γ≡Δ) (tyFund Γ⊢B)) (tyEqStability (ctxEqFund ⊢Γ≡Δ) (tyEqFund Γ⊢A≡B))

-- tyEqFund  : Γ T.⊢ A ≡ⱼ B → Γ ⊢ A ≡ⱼ B
tyEqFund (T.tyEqJdg u Γ⊢A≡B∈u) = tyEqJdg u (tmEqFund Γ⊢A≡B∈u)

-- tmEqFund  : Γ T.⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ≡ⱼ b ∷ A
tmEqFund eq with eq
-- Eq
...| T.TmEqSym Γ⊢b≡a∷A = TmEqSym (tmEqFund Γ⊢b≡a∷A)
...| T.TmEqTrans Γ⊢a≡b∷A Γ⊢b≡c∷A = TmEqTrans (tmEqFund Γ⊢a≡b∷A) (tmEqFund Γ⊢b≡c∷A)
-- Congruence
...| T.TmEqLam Γ◁A⊢a≡b∷B = let
    Γ◁A⊢a≡b∷B' = tmEqFund Γ◁A⊢a≡b∷B
    ⊢Γ◁A = tmEqWfCtx Γ◁A⊢a≡b∷B'
    _ , Γ⊢A = ctxExtInversion ⊢Γ◁A
  in TmEqLam Γ⊢A Γ◁A⊢a≡b∷B'
...| T.TmEqPi Γ⊢A≡B∷U Γ◁A⊢C≡D∷U = let
    Γ⊢A≡B∷U' = tmEqFund Γ⊢A≡B∷U
    Γ◁A⊢C≡D∷U' = tmEqFund Γ◁A⊢C≡D∷U
    _ , Γ⊢A = ctxExtInversion (tmEqWfCtx Γ◁A⊢C≡D∷U')
  in TmEqPi Γ⊢A Γ⊢A≡B∷U' Γ◁A⊢C≡D∷U'
...| T.TmEqApp Γ⊢PiAB Γ⊢f≡g∷PiAB Γ⊢a≡b∷A = TmEqApp (tyFund Γ⊢PiAB) (tmEqFund Γ⊢f≡g∷PiAB) (tmEqFund Γ⊢a≡b∷A)
...| T.TmEqId A≡B a≡a′ b≡b′ = TmEqId (tmEqFund A≡B) (tmEqFund a≡a′) (tmEqFund b≡b′)
...| T.TmEqJ A a b P d p =
  TmEqJ (tmEqFund A) (tmEqFund a) (tmEqFund b) (tmEqFund P) (tmEqFund d) (tmEqFund p)
...| T.TmEqSucc Γ⊢a≡b∷Nat = TmEqSucc (tmEqFund Γ⊢a≡b∷Nat)
...| T.TmEqNatElim Γ◁ℕ⊢A₁≡A₂ Γ⊢a₁≡a₂∷A₁[id◀Z] Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1] Γ⊢c₁≡c₂∷Nat = let
    Γ◁ℕ⊢A₁≡A₂' = tyEqFund Γ◁ℕ⊢A₁≡A₂
    step = tmEqFund Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1]
    _ , Γ◁ℕ⊢A₁ = ctxExtInversion (tmEqWfCtx step)
  in TmEqNatElim Γ◁ℕ⊢A₁ Γ◁ℕ⊢A₁≡A₂' (tmEqFund Γ⊢a₁≡a₂∷A₁[id◀Z]) step (tmEqFund Γ⊢c₁≡c₂∷Nat)
...| T.TmEqLiftT p = TmEqLiftT (tmEqFund p)
...| T.TmEqQuote p = TmEqQuote (tmEqFund p)
...| T.TmEqSplice p q = TmEqSplice (tyFund p) (tmEqFund q)
...| T.TmEqU p = TmEqU (tmEqFund p)
...| T.TmEqThunk p = TmEqThunk (tmEqFund p)
...| T.TmEqForce p q = TmEqForce (tyFund p) (tmEqFund q)
...| T.TmEqFree p = TmEqFree (tmEqFund p)
...| T.TmEqRet p = TmEqRet (tmEqFund p)
...| T.TmEqBind p q r u = TmEqBind (tyEqFund p) (tyEqFund q) (tmEqFund r) (tmEqFund u)
...| T.TmEqIdSubst Δ⊢A Δ⊢a Δ⊢b Γ⊢γ =
  TmEqIdSubst (tmFund Δ⊢A) (tmFund Δ⊢a) (tmFund Δ⊢b) (sbFund Γ⊢γ)
...| T.TmEqReflSubst Δ⊢a Γ⊢γ = TmEqReflSubst (tmFund Δ⊢a) (sbFund Γ⊢γ)
...| T.TmEqJSubst t s = TmEqJSubst (tmFund t) (sbFund s)
...| T.TmEqNatSubst Γ⊢γ⇒Δ = TmEqNatSubst (sbFund Γ⊢γ⇒Δ)
...| T.TmEqZeroSubst Γ⊢γ⇒Δ = TmEqZeroSubst (sbFund Γ⊢γ⇒Δ)
...| T.TmEqSuccSubst Δ⊢Succa∷Nat Γ⊢γ⇒Δ = TmEqSuccSubst (tmFund Δ⊢Succa∷Nat) (sbFund Γ⊢γ⇒Δ)
...| T.TmEqNatElimSubst Δ⊢NatElim∷A[id◀c] Γ⊢γ⇒Δ = TmEqNatElimSubst (tmFund Δ⊢NatElim∷A[id◀c]) (sbFund Γ⊢γ⇒Δ)
...| T.TmEqLiftTSubst p q = TmEqLiftTSubst (tmFund p) (sbFund q)
...| T.TmEqQuoteSubst p q = TmEqQuoteSubst (tmFund p) (sbFund q)
...| T.TmEqSpliceSubst p q r = TmEqSpliceSubst (tyFund p) (tmFund q) (sbFund r)
...| T.TmEqThunkTySubst p q = TmEqThunkTySubst (tmFund p) (sbFund q)
...| T.TmEqThunkSubst p q = TmEqThunkSubst (tmFund p) (sbFund q)
...| T.TmEqForceSubst p q r = TmEqForceSubst (tyFund p) (tmFund q) (sbFund r)
...| T.TmEqFreeSubst p q = TmEqFreeSubst (tmFund p) (sbFund q)
...| T.TmEqRetSubst p q = TmEqRetSubst (tmFund p) (sbFund q)
...| T.TmEqBindSubst p q r u v = TmEqBindSubst (tyFund p) (tyFund q) (tmFund r) (tmFund u) (sbFund v)
...| T.TmEqIdBeta A a P d = TmEqIdBeta (tmFund A) (tmFund a) (tmFund P) (tmFund d)
...| T.TmEqNatElimZero Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] = TmEqNatElimZero (tyFund Γ◁ℕ⊢A) (tmFund Γ⊢a∷A[id◀Z]) (tmFund Γ◁ℕ◁A⊢b∷A[drop2◀SVar1])
...| T.TmEqNatElimSucc Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] Γ⊢c∷ℕ = TmEqNatElimSucc (tyFund Γ◁ℕ⊢A) (tmFund Γ⊢a∷A[id◀Z]) (tmFund Γ◁ℕ◁A⊢b∷A[drop2◀SVar1]) (tmFund Γ⊢c∷ℕ)
...| T.TmEqSpliceBeta p = TmEqSpliceBeta (tmFund p)
...| T.TmEqForceBeta p = TmEqForceBeta (tmFund p)
...| T.TmEqBindBeta p q r u = TmEqBindBeta (tyFund p) (tyFund q) (tmFund r) (tmFund u)
...| T.TmEqUEta p q = TmEqUEta (tyFund p) (tmFund q)
...| T.TmEqSig₁ A = TmEqSig₁ (tmEqFund A)
...| T.TmEqTuple₁ a = TmEqTuple₁ (tmEqFund a)
...| T.TmEqFst₁ A p = TmEqFst₁ (tyFund A) (tmEqFund p)
...| T.TmEqSnd₁ A p = TmEqSnd₁ (tyFund A) (tmEqFund p)
...| T.TmEqSigma A dom cod = TmEqSigma (tyFund A) (tmEqFund dom) (tmEqFund cod)
...| T.TmEqPair A B a b = TmEqPair (tyFund A) (tyFund B) (tmEqFund a) (tmEqFund b)
...| T.TmEqFst A B p = TmEqFst (tyFund A) (tyFund B) (tmEqFund p)
...| T.TmEqSnd A B p = TmEqSnd (tyFund A) (tyFund B) (tmEqFund p)
...| T.TmEqSubst Δ⊢a≡b∷A Γ⊢γ₁≡γ₂⇒Δ = TmEqSubst (tmEqFund Δ⊢a≡b∷A) (sbEqFund Γ⊢γ₁≡γ₂⇒Δ)
...| T.TmEqCum Γ⊢A≡B∷U = TmEqCum (tmEqFund Γ⊢A≡B∷U)
...| T.TmEqConv Γ⊢a≡b∷A Γ⊢A≡B = TmEqConv (tmEqFund Γ⊢a≡b∷A) (tyEqFund Γ⊢A≡B)
-- Subst Computation
...| T.TmEqSubstId Γ⊢a∷A = TmEqSubstId (tmFund Γ⊢a∷A)
...| T.TmEqSubstVarExt Δ⊢Var0∷A Γ⊢γ◀a⇒Δ = TmEqSubstVarExt (tmFund Δ⊢Var0∷A) (sbFund Γ⊢γ◀a⇒Δ)
...| T.TmEqSubstVarDrop Δ⊢VarX∷A Γ⊢dropY⇒Δ = TmEqSubstVarDrop (tmFund Δ⊢VarX∷A) (sbFund Γ⊢dropY⇒Δ)
...| T.TmEqLamSubst Δ⊢Lama∷PiAB Γ⊢γ⇒Δ = TmEqLamSubst (tmFund Δ⊢Lama∷PiAB) (sbFund Γ⊢γ⇒Δ)
...| T.TmEqPiSubst Δ⊢PiAB∷U Γ⊢γ⇒Δ = TmEqPiSubst (tmFund Δ⊢PiAB∷U) (sbFund Γ⊢γ⇒Δ)
...| T.TmEqAppSubst Δ⊢fa∷A Γ⊢γ⇒Δ = TmEqAppSubst (tmFund Δ⊢fa∷A) (sbFund Γ⊢γ⇒Δ)
...| T.TmEqSig₀Subst g = TmEqSig₀Subst (sbFund g)
...| T.TmEqTuple₀Subst g = TmEqTuple₀Subst (sbFund g)
...| T.TmEqSig₁Subst A g = TmEqSig₁Subst (tmFund A) (sbFund g)
...| T.TmEqTuple₁Subst a g = TmEqTuple₁Subst (tmFund a) (sbFund g)
...| T.TmEqSigmaSubst A B g = TmEqSigmaSubst (tmFund A) (tmFund B) (sbFund g)
...| T.TmEqPairSubst A B a b g = TmEqPairSubst (tyFund A) (tyFund B) (tmFund a) (tmFund b) (sbFund g)
...| T.TmEqFst₁Subst A p g = TmEqFst₁Subst (tyFund A) (tmFund p) (sbFund g)
...| T.TmEqFstSubst A B p g = TmEqFstSubst (tyFund A) (tyFund B) (tmFund p) (sbFund g)
...| T.TmEqSnd₁Subst A p g = TmEqSnd₁Subst (tyFund A) (tmFund p) (sbFund g)
...| T.TmEqSndSubst A B p g = TmEqSndSubst (tyFund A) (tyFund B) (tmFund p) (sbFund g)
...| T.TmEqSubstSubst Ξ⊢a∷A Δ⊢δ⇒Ξ Γ⊢γ⇒Δ = TmEqSubstSubst (tmFund Ξ⊢a∷A) (sbFund Δ⊢δ⇒Ξ) (sbFund Γ⊢γ⇒Δ)
...| T.TmEqUSubst Γ⊢γ⇒Δ = TmEqUSubst (sbFund Γ⊢γ⇒Δ)
-- β rules
...| T.TmEqPiBeta Γ⊢A Γ◁A⊢b∷B Γ⊢a∷A = TmEqPiBeta (tyFund Γ⊢A) (tmFund Γ◁A⊢b∷B) (tmFund Γ⊢a∷A)
...| T.TmEqFst₁Beta a = TmEqFst₁Beta (tmFund a)
...| T.TmEqSnd₁Beta a = TmEqSnd₁Beta (tmFund a)
...| T.TmEqFstBeta A B a b = TmEqFstBeta (tyFund A) (tyFund B) (tmFund a) (tmFund b)
...| T.TmEqSndBeta A B a b = TmEqSndBeta (tyFund A) (tyFund B) (tmFund a) (tmFund b)
-- Π-η
...| T.TmEqSig₁Eta A p = TmEqSig₁Eta (tyFund A) (tmFund p)
...| T.TmEqSigmaEta A B p = TmEqSigmaEta (tyFund A) (tyFund B) (tmFund p)
...| T.TmEqPiEta Γ⊢f∷PiAB = TmEqPiEta (tmFund Γ⊢f∷PiAB)

-- sbEqFund  : Γ T.⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
sbEqFund eq with eq
-- Eq
...| T.SbEqSym Γ⊢γ₂≡γ₁⇒Δ = SbEqSym (sbEqFund Γ⊢γ₂≡γ₁⇒Δ)
...| T.SbEqTrans Γ⊢γ₁≡γ₂⇒Δ Γ⊢γ₂≡γ₃⇒Δ = SbEqTrans (sbEqFund Γ⊢γ₁≡γ₂⇒Δ) (sbEqFund Γ⊢γ₂≡γ₃⇒Δ)
-- congruence
...| T.SbEqExt Γ⊢γ₁≡γ₂⇒Δ Δ⊢A Γ⊢a≡b∷Aγ₁ = SbEqExt (sbEqFund Γ⊢γ₁≡γ₂⇒Δ) (tyFund Δ⊢A) (tmEqFund Γ⊢a≡b∷Aγ₁)
...| T.SbEqComp Δ⊢δ₁≡δ₂⇒Ξ Γ⊢γ₁≡γ₂⇒Δ = SbEqComp (sbEqFund Δ⊢δ₁≡δ₂⇒Ξ) (sbEqFund Γ⊢γ₁≡γ₂⇒Δ)
...| T.SbEqConv Γ⊢γ₁≡γ₂⇒Δ₁ ⊢Δ₁≡Δ₂ = SbEqConv (sbEqFund Γ⊢γ₁≡γ₂⇒Δ₁) (ctxEqFund ⊢Δ₁≡Δ₂)
-- Computation
...| T.SbEqCompAssoc Ξ⊢ξ⇒Θ Δ⊢δ⇒Ξ Γ⊢γ⇒Δ = SbEqCompAssoc (sbFund Ξ⊢ξ⇒Θ) (sbFund Δ⊢δ⇒Ξ) (sbFund Γ⊢γ⇒Δ)
...| T.SbEqIdₗ Δ⊢id⇒Ξ Γ⊢γ⇒Δ = SbEqIdₗ (sbFund Δ⊢id⇒Ξ) (sbFund Γ⊢γ⇒Δ)
...| T.SbEqIdᵣ Δ⊢γ⇒Ξ Γ⊢id⇒Δ = SbEqIdᵣ (sbFund Δ⊢γ⇒Ξ) (sbFund Γ⊢id⇒Δ)
...| T.SbEqExtVar Γ⊢Var0∷A = SbEqExtVar (tmFund Γ⊢Var0∷A)
...| T.SbEqDropExt Δ⊢drop1⇒Ξ Γ⊢γ◀a⇒Δ = SbEqDropExt (sbFund Δ⊢drop1⇒Ξ) (sbFund Γ⊢γ◀a⇒Δ)
...| T.SbEqDropComp Δ⊢dropX⇒Ξ Γ⊢drop1⇒Δ = SbEqDropComp (sbFund Δ⊢dropX⇒Ξ) (sbFund Γ⊢drop1⇒Δ)
...| T.SbEqExtComp Δ⊢δ◀a⇒Ξ Γ⊢γ⇒Δ = SbEqExtComp (sbFund Δ⊢δ◀a⇒Ξ) (sbFund Γ⊢γ⇒Δ)
