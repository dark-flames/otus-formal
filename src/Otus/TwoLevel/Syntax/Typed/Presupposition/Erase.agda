{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Presupposition.Erase where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base

import Otus.TwoLevel.Syntax.Typed.Presupposition.Base as P

open Product

private
  variable
    Γ Δ : Context
    A B : Tm _
    a b : Tm _
    γ γ₁ γ₂  : Substitution

ctxErase : P.⊢ Γ → ⊢ Γ
tyErase  : Γ P.⊢ A → Γ ⊢ A
tmErase  : Γ P.⊢ a ∷ A → Γ ⊢ a ∷ A
sbErase  : Γ P.⊢ γ ⇒ Δ → Γ ⊢ γ ⇒ Δ

tyEqErase  : Γ P.⊢ A ≡ⱼ B → Γ ⊢ A ≡ⱼ B
ctxEqErase : P.⊢ Γ ≡ⱼ Δ → ⊢ Γ ≡ⱼ Δ
tmEqErase  : Γ P.⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ≡ⱼ b ∷ A
sbEqErase  : Γ P.⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ

-- tyErase  : Γ P.⊢ A → Γ ⊢ A
tyErase (P.tyJdg u Γ⊢A∈u) = tyJdg u (tmErase Γ⊢A∈u)

-- tyEqErase  : Γ P.⊢ A ≡ⱼ B → Γ ⊢ A ≡ⱼ B
tyEqErase (P.tyEqJdg u Γ⊢A≡B∈u) = tyEqJdg u (tmEqErase Γ⊢A≡B∈u)

-- ctxErase : P.⊢ Γ → ⊢ Γ
ctxErase ctx with ctx
...| P.CEmp = CEmp
...| P.CExt ⊢Γ Γ⊢A = CExt (ctxErase ⊢Γ) (tyErase Γ⊢A)

-- tmErase  : Γ P.⊢ a ∷ A → Γ ⊢ a ∷ A
tmErase tm with tm
...| P.TmVarᶻ Γ⊢A = TmVarᶻ (tyErase Γ⊢A)
...| P.TmVarˢ Γ⊢VarX∷A Γ⊢B = TmVarˢ (tmErase Γ⊢VarX∷A) (tyErase Γ⊢B)
...| P.TmPi Γ⊢A∈u₁ Γ◁A⊢B∈u₂ = TmPi (tmErase Γ⊢A∈u₁) (tmErase Γ◁A⊢B∈u₂)
...| P.TmLam _ Γ◁A⊢b∷B = TmLam (tmErase Γ◁A⊢b∷B)
...| P.TmApp Γ⊢f∷PiAB Γ⊢a∷A = TmApp (tmErase Γ⊢f∷PiAB) (tmErase Γ⊢a∷A)
...| P.TmSig₀ Γ = TmSig₀ (ctxErase Γ)
...| P.TmTuple₀ Γ = TmTuple₀ (ctxErase Γ)
...| P.TmId Γ⊢A Γ⊢a Γ⊢b = TmId (tmErase Γ⊢A) (tmErase Γ⊢a) (tmErase Γ⊢b)
...| P.TmRefl Γ⊢a = TmRefl (tmErase Γ⊢a)
...| P.TmJ A a b P d p =
  TmJ (tmErase A) (tmErase a) (tmErase b) (tmErase P) (tmErase d) (tmErase p)
...| P.TmNat ⊢Γ = TmNat (ctxErase ⊢Γ)
...| P.TmZero ⊢Γ = TmZero (ctxErase ⊢Γ)
...| P.TmSucc Γ⊢a∷Nat = TmSucc (tmErase Γ⊢a∷Nat)
...| P.TmNatElim Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] Γ⊢c∷Nat =
  TmNatElim
    (tyErase Γ◁ℕ⊢A)
    (tmErase Γ⊢a∷A[id◀Z])
    (tmErase Γ◁ℕ◁A⊢b∷A[drop2◀SVar1])
    (tmErase Γ⊢c∷Nat)
...| P.TmLiftT p = TmLiftT (tmErase p)
...| P.TmQuote p = TmQuote (tmErase p)
...| P.TmSplice p q = TmSplice (tyErase p) (tmErase q)
...| P.TmU p = TmU (tmErase p)
...| P.TmThunk p = TmThunk (tmErase p)
...| P.TmForce p q = TmForce (tyErase p) (tmErase q)
...| P.TmFree p = TmFree (tmErase p)
...| P.TmRet p = TmRet (tmErase p)
...| P.TmBind p q r u = TmBind (tyErase p) (tyErase q) (tmErase r) (tmErase u)
...| P.TmSig₁ A = TmSig₁ (tmErase A)
...| P.TmTuple₁ a = TmTuple₁ (tmErase a)
...| P.TmFst₁ A p = TmFst₁ (tyErase A) (tmErase p)
...| P.TmSnd₁ A p = TmSnd₁ (tyErase A) (tmErase p)
...| P.TmSigma A B = TmSigma (tmErase A) (tmErase B)
...| P.TmPair A B a b = TmPair (tyErase A) (tyErase B) (tmErase a) (tmErase b)
...| P.TmFst A B p = TmFst (tyErase A) (tyErase B) (tmErase p)
...| P.TmSnd A B p = TmSnd (tyErase A) (tyErase B) (tmErase p)
...| P.TmSubst Δ⊢a∷A Γ⊢γ⇒Δ = TmSubst (tmErase Δ⊢a∷A) (sbErase Γ⊢γ⇒Δ)
...| P.TmUniv ⊢Γ = TmUniv (ctxErase ⊢Γ)
...| P.TmCum Γ⊢A∈u = TmCum (tmErase Γ⊢A∈u)
...| P.TmTyConv Γ⊢a∷A Γ⊢A≡B = TmTyConv (tmErase Γ⊢a∷A) (tyEqErase Γ⊢A≡B)

-- sbErase  : Γ P.⊢ γ ⇒ Δ → Γ ⊢ γ ⇒ Δ
sbErase sb with sb
...| P.SbId ⊢Γ = SbId (ctxErase ⊢Γ)
...| P.SbDropˢ Γ⊢dropX⇒Δ Γ⊢A = SbDropˢ (sbErase Γ⊢dropX⇒Δ) (tyErase Γ⊢A)
...| P.SbExt Γ⊢γ⇒Δ Δ⊢A Γ⊢a∷Aγ = SbExt (sbErase Γ⊢γ⇒Δ) (tyErase Δ⊢A) (tmErase Γ⊢a∷Aγ)
...| P.SbComp Δ⊢δ⇒Ξ Γ⊢γ⇒Δ = SbComp (sbErase Δ⊢δ⇒Ξ) (sbErase Γ⊢γ⇒Δ)
...| P.SbConv Γ⊢γ⇒Δ₁ ⊢Δ₁≡Δ₂ = SbConv (sbErase Γ⊢γ⇒Δ₁) (ctxEqErase ⊢Δ₁≡Δ₂)

-- ctxEqErase : P.⊢ Γ ≡ⱼ Δ → ⊢ Γ ≡ⱼ Δ
ctxEqErase ctxEq with ctxEq
...| P.CEqEmp = CEqRefl CEmp
-- The base rule needs the premises in Γ. The last three premises
-- of P.CEqExt give the corresponding judgments in Δ.
...| P.CEqExt ⊢Γ≡Δ Γ⊢A Γ⊢B Γ⊢A≡B _ _ _ =
  CEqExt (ctxEqErase ⊢Γ≡Δ) (tyErase Γ⊢A) (tyErase Γ⊢B) (tyEqErase Γ⊢A≡B)

-- tmEqErase  : Γ P.⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ≡ⱼ b ∷ A
tmEqErase tmEq with tmEq
...| P.TmEqSym Γ⊢b≡a∷A = TmEqSym (tmEqErase Γ⊢b≡a∷A)
...| P.TmEqTrans Γ⊢a≡b∷A Γ⊢b≡c∷A = TmEqTrans (tmEqErase Γ⊢a≡b∷A) (tmEqErase Γ⊢b≡c∷A)
-- Congruence
...| P.TmEqLam _ Γ◁A⊢a≡b∷B = TmEqLam (tmEqErase Γ◁A⊢a≡b∷B)
...| P.TmEqPi _ Γ⊢A≡B∈u₁ Γ◁A⊢C≡D∈u₂ = TmEqPi (tmEqErase Γ⊢A≡B∈u₁) (tmEqErase Γ◁A⊢C≡D∈u₂)
...| P.TmEqApp Γ⊢PiAB Γ⊢f≡g∷PiAB Γ⊢a≡b∷A =
  TmEqApp (tyErase Γ⊢PiAB) (tmEqErase Γ⊢f≡g∷PiAB) (tmEqErase Γ⊢a≡b∷A)
...| P.TmEqId A≡B a≡a′ b≡b′ = TmEqId (tmEqErase A≡B) (tmEqErase a≡a′) (tmEqErase b≡b′)
...| P.TmEqJ A a b P d p =
  TmEqJ (tmEqErase A) (tmEqErase a) (tmEqErase b) (tmEqErase P) (tmEqErase d) (tmEqErase p)
...| P.TmEqSucc Γ⊢a≡b∷Nat = TmEqSucc (tmEqErase Γ⊢a≡b∷Nat)
...| P.TmEqNatElim _ Γ◁ℕ⊢A₁≡A₂ Γ⊢a₁≡a₂∷A₁[id◀Z] Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1] Γ⊢c₁≡c₂∷Nat =
  TmEqNatElim
    (tyEqErase Γ◁ℕ⊢A₁≡A₂)
    (tmEqErase Γ⊢a₁≡a₂∷A₁[id◀Z])
    (tmEqErase Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1])
    (tmEqErase Γ⊢c₁≡c₂∷Nat)
...| P.TmEqLiftT p = TmEqLiftT (tmEqErase p)
...| P.TmEqQuote p = TmEqQuote (tmEqErase p)
...| P.TmEqSplice p q = TmEqSplice (tyErase p) (tmEqErase q)
...| P.TmEqU p = TmEqU (tmEqErase p)
...| P.TmEqThunk p = TmEqThunk (tmEqErase p)
...| P.TmEqForce p q = TmEqForce (tyErase p) (tmEqErase q)
...| P.TmEqFree p = TmEqFree (tmEqErase p)
...| P.TmEqRet p = TmEqRet (tmEqErase p)
...| P.TmEqBind p q r u = TmEqBind (tyEqErase p) (tyEqErase q) (tmEqErase r) (tmEqErase u)
...| P.TmEqIdSubst Δ⊢A Δ⊢a Δ⊢b Γ⊢γ =
  TmEqIdSubst (tmErase Δ⊢A) (tmErase Δ⊢a) (tmErase Δ⊢b) (sbErase Γ⊢γ)
...| P.TmEqReflSubst Δ⊢a Γ⊢γ = TmEqReflSubst (tmErase Δ⊢a) (sbErase Γ⊢γ)
...| P.TmEqJSubst t s = TmEqJSubst (tmErase t) (sbErase s)
...| P.TmEqNatSubst Γ⊢γ⇒Δ = TmEqNatSubst (sbErase Γ⊢γ⇒Δ)
...| P.TmEqZeroSubst Γ⊢γ⇒Δ = TmEqZeroSubst (sbErase Γ⊢γ⇒Δ)
...| P.TmEqSuccSubst Δ⊢Sa∷Nat Γ⊢γ⇒Δ = TmEqSuccSubst (tmErase Δ⊢Sa∷Nat) (sbErase Γ⊢γ⇒Δ)
...| P.TmEqNatElimSubst Δ⊢elim∷Ac Γ⊢γ⇒Δ = TmEqNatElimSubst (tmErase Δ⊢elim∷Ac) (sbErase Γ⊢γ⇒Δ)
...| P.TmEqLiftTSubst p q = TmEqLiftTSubst (tmErase p) (sbErase q)
...| P.TmEqQuoteSubst p q = TmEqQuoteSubst (tmErase p) (sbErase q)
...| P.TmEqSpliceSubst p q r = TmEqSpliceSubst (tyErase p) (tmErase q) (sbErase r)
...| P.TmEqThunkTySubst p q = TmEqThunkTySubst (tmErase p) (sbErase q)
...| P.TmEqThunkSubst p q = TmEqThunkSubst (tmErase p) (sbErase q)
...| P.TmEqForceSubst p q r = TmEqForceSubst (tyErase p) (tmErase q) (sbErase r)
...| P.TmEqFreeSubst p q = TmEqFreeSubst (tmErase p) (sbErase q)
...| P.TmEqRetSubst p q = TmEqRetSubst (tmErase p) (sbErase q)
...| P.TmEqBindSubst p q r u v = TmEqBindSubst (tyErase p) (tyErase q) (tmErase r) (tmErase u) (sbErase v)
...| P.TmEqIdBeta A a P d = TmEqIdBeta (tmErase A) (tmErase a) (tmErase P) (tmErase d)
...| P.TmEqNatElimZero Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] =
  TmEqNatElimZero (tyErase Γ◁ℕ⊢A) (tmErase Γ⊢a∷A[id◀Z]) (tmErase Γ◁ℕ◁A⊢b∷A[drop2◀SVar1])
...| P.TmEqNatElimSucc Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] Γ⊢c∷Nat =
  TmEqNatElimSucc
    (tyErase Γ◁ℕ⊢A)
    (tmErase Γ⊢a∷A[id◀Z])
    (tmErase Γ◁ℕ◁A⊢b∷A[drop2◀SVar1])
    (tmErase Γ⊢c∷Nat)
...| P.TmEqSpliceBeta p = TmEqSpliceBeta (tmErase p)
...| P.TmEqForceBeta p = TmEqForceBeta (tmErase p)
...| P.TmEqBindBeta p q r u = TmEqBindBeta (tyErase p) (tyErase q) (tmErase r) (tmErase u)
...| P.TmEqUEta p q = TmEqUEta (tyErase p) (tmErase q)
...| P.TmEqSig₁ A = TmEqSig₁ (tmEqErase A)
...| P.TmEqTuple₁ a = TmEqTuple₁ (tmEqErase a)
...| P.TmEqFst₁ A p = TmEqFst₁ (tyErase A) (tmEqErase p)
...| P.TmEqSnd₁ A p = TmEqSnd₁ (tyErase A) (tmEqErase p)
...| P.TmEqSigma A dom cod = TmEqSigma (tyErase A) (tmEqErase dom) (tmEqErase cod)
...| P.TmEqPair A B a b = TmEqPair (tyErase A) (tyErase B) (tmEqErase a) (tmEqErase b)
...| P.TmEqFst A B p = TmEqFst (tyErase A) (tyErase B) (tmEqErase p)
...| P.TmEqSnd A B p = TmEqSnd (tyErase A) (tyErase B) (tmEqErase p)
...| P.TmEqSubst Δ⊢a≡b∷A Γ⊢γ₁≡γ₂⇒Δ = TmEqSubst (tmEqErase Δ⊢a≡b∷A) (sbEqErase Γ⊢γ₁≡γ₂⇒Δ)
...| P.TmEqCum Γ⊢A≡B∈u = TmEqCum (tmEqErase Γ⊢A≡B∈u)
...| P.TmEqConv Γ⊢a≡b∷A Γ⊢A≡B = TmEqConv (tmEqErase Γ⊢a≡b∷A) (tyEqErase Γ⊢A≡B)
-- Substitution computation
...| P.TmEqSubstId Γ⊢a∷A = TmEqSubstId (tmErase Γ⊢a∷A)
...| P.TmEqSubstVarExt Δ⊢Var0∷A Γ⊢γ◀a⇒Δ = TmEqSubstVarExt (tmErase Δ⊢Var0∷A) (sbErase Γ⊢γ◀a⇒Δ)
...| P.TmEqSubstVarDrop Δ⊢VarX∷A Γ⊢dropY⇒Δ =
  TmEqSubstVarDrop (tmErase Δ⊢VarX∷A) (sbErase Γ⊢dropY⇒Δ)
...| P.TmEqLamSubst Δ⊢λa∷PiAB Γ⊢γ⇒Δ = TmEqLamSubst (tmErase Δ⊢λa∷PiAB) (sbErase Γ⊢γ⇒Δ)
...| P.TmEqPiSubst Δ⊢PiAB∈u Γ⊢γ⇒Δ = TmEqPiSubst (tmErase Δ⊢PiAB∈u) (sbErase Γ⊢γ⇒Δ)
...| P.TmEqAppSubst Δ⊢f∙a∷A Γ⊢γ⇒Δ = TmEqAppSubst (tmErase Δ⊢f∙a∷A) (sbErase Γ⊢γ⇒Δ)
...| P.TmEqSig₀Subst g = TmEqSig₀Subst (sbErase g)
...| P.TmEqTuple₀Subst g = TmEqTuple₀Subst (sbErase g)
...| P.TmEqSig₁Subst A g = TmEqSig₁Subst (tmErase A) (sbErase g)
...| P.TmEqTuple₁Subst a g = TmEqTuple₁Subst (tmErase a) (sbErase g)
...| P.TmEqSigmaSubst A B g = TmEqSigmaSubst (tmErase A) (tmErase B) (sbErase g)
...| P.TmEqPairSubst A B a b g = TmEqPairSubst (tyErase A) (tyErase B) (tmErase a) (tmErase b) (sbErase g)
...| P.TmEqFst₁Subst A p g = TmEqFst₁Subst (tyErase A) (tmErase p) (sbErase g)
...| P.TmEqFstSubst A B p g = TmEqFstSubst (tyErase A) (tyErase B) (tmErase p) (sbErase g)
...| P.TmEqSnd₁Subst A p g = TmEqSnd₁Subst (tyErase A) (tmErase p) (sbErase g)
...| P.TmEqSndSubst A B p g = TmEqSndSubst (tyErase A) (tyErase B) (tmErase p) (sbErase g)
...| P.TmEqSubstSubst Ξ⊢a∷A Δ⊢δ⇒Ξ Γ⊢γ⇒Δ =
  TmEqSubstSubst (tmErase Ξ⊢a∷A) (sbErase Δ⊢δ⇒Ξ) (sbErase Γ⊢γ⇒Δ)
...| P.TmEqUSubst Γ⊢γ⇒Δ = TmEqUSubst (sbErase Γ⊢γ⇒Δ)
-- β rules
...| P.TmEqPiBeta Γ⊢A Γ◁A⊢b∷B Γ⊢a∷A = TmEqPiBeta (tyErase Γ⊢A) (tmErase Γ◁A⊢b∷B) (tmErase Γ⊢a∷A)
...| P.TmEqFst₁Beta a = TmEqFst₁Beta (tmErase a)
...| P.TmEqSnd₁Beta a = TmEqSnd₁Beta (tmErase a)
...| P.TmEqFstBeta A B a b = TmEqFstBeta (tyErase A) (tyErase B) (tmErase a) (tmErase b)
...| P.TmEqSndBeta A B a b = TmEqSndBeta (tyErase A) (tyErase B) (tmErase a) (tmErase b)
-- Π-η
...| P.TmEqSig₁Eta A p = TmEqSig₁Eta (tyErase A) (tmErase p)
...| P.TmEqSigmaEta A B p = TmEqSigmaEta (tyErase A) (tyErase B) (tmErase p)
...| P.TmEqPiEta Γ⊢f∷PiAB = TmEqPiEta (tmErase Γ⊢f∷PiAB)

-- sbEqErase  : Γ P.⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
sbEqErase sbEq with sbEq
...| P.SbEqSym Γ⊢γ₂≡γ₁⇒Δ = SbEqSym (sbEqErase Γ⊢γ₂≡γ₁⇒Δ)
...| P.SbEqTrans Γ⊢γ₁≡γ₂⇒Δ Γ⊢γ₂≡γ₃⇒Δ = SbEqTrans (sbEqErase Γ⊢γ₁≡γ₂⇒Δ) (sbEqErase Γ⊢γ₂≡γ₃⇒Δ)
...| P.SbEqExt Γ⊢γ₁≡γ₂⇒Δ Δ⊢A Γ⊢a≡b∷Aγ₁ =
  SbEqExt (sbEqErase Γ⊢γ₁≡γ₂⇒Δ) (tyErase Δ⊢A) (tmEqErase Γ⊢a≡b∷Aγ₁)
...| P.SbEqComp Δ⊢δ₁≡δ₂⇒Ξ Γ⊢γ₁≡γ₂⇒Δ = SbEqComp (sbEqErase Δ⊢δ₁≡δ₂⇒Ξ) (sbEqErase Γ⊢γ₁≡γ₂⇒Δ)
...| P.SbEqConv Γ⊢γ₁≡γ₂⇒Δ₁ ⊢Δ₁≡Δ₂ = SbEqConv (sbEqErase Γ⊢γ₁≡γ₂⇒Δ₁) (ctxEqErase ⊢Δ₁≡Δ₂)
...| P.SbEqCompAssoc Ξ⊢ξ⇒Θ Δ⊢δ⇒Ξ Γ⊢γ⇒Δ =
  SbEqCompAssoc (sbErase Ξ⊢ξ⇒Θ) (sbErase Δ⊢δ⇒Ξ) (sbErase Γ⊢γ⇒Δ)
...| P.SbEqIdₗ Δ⊢id⇒Ξ Γ⊢γ⇒Δ = SbEqIdₗ (sbErase Δ⊢id⇒Ξ) (sbErase Γ⊢γ⇒Δ)
...| P.SbEqIdᵣ Δ⊢γ⇒Ξ Γ⊢id⇒Δ = SbEqIdᵣ (sbErase Δ⊢γ⇒Ξ) (sbErase Γ⊢id⇒Δ)
...| P.SbEqExtVar Γ⊢Var0∷A = SbEqExtVar (tmErase Γ⊢Var0∷A)
...| P.SbEqDropExt Δ⊢drop1⇒Ξ Γ⊢γ◀a⇒Δ = SbEqDropExt (sbErase Δ⊢drop1⇒Ξ) (sbErase Γ⊢γ◀a⇒Δ)
...| P.SbEqDropComp Δ⊢dropX⇒Ξ Γ⊢drop1⇒Δ = SbEqDropComp (sbErase Δ⊢dropX⇒Ξ) (sbErase Γ⊢drop1⇒Δ)
...| P.SbEqExtComp Δ⊢δ◀a⇒Ξ Γ⊢γ⇒Δ = SbEqExtComp (sbErase Δ⊢δ◀a⇒Ξ) (sbErase Γ⊢γ⇒Δ)
