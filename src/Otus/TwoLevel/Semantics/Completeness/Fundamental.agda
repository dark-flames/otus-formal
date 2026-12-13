{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Fundamental where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
import Otus.TwoLevel.Syntax.Typed.Presupposition.Base as P
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Completeness.Validity
open import Otus.TwoLevel.Semantics.Completeness.Rules.Sigma
open import Otus.TwoLevel.Semantics.Completeness.Rules.Id
open import Otus.TwoLevel.Semantics.Completeness.Rules.J
open import Otus.TwoLevel.Semantics.Completeness.Rules.Bridge
open import Otus.TwoLevel.Semantics.Completeness.Rules.Pi
open import Otus.TwoLevel.Semantics.Completeness.Rules.Nat
open import Otus.TwoLevel.Semantics.Completeness.Rules.Subst
open import Otus.TwoLevel.Semantics.Completeness.Rules.Computation

open import Otus.TwoLevel.Semantics.Completeness.Rules.Adjunction

open Product
open Related

private
  variable
    Γ Δ : Context
    A B a b c T : Tm _
    γ δ : Substitution
    u : Universe

  validCum : Γ ⊨ A ≡ B ∷ Univ u → Γ ⊨ A ≡ B ∷ Univ (lsuc u)
  validCum {u = u} (_ , Γ⊨A≡B∈u) = lsuc (lsuc u) , λ ρ~θ →
    asTerms (raiseAt (⊆-lsucᵣ ⊆-refl) (asTypes (Γ⊨A≡B∈u ρ~θ)))

validCtx : P.⊢ Γ → ⊨ Γ
validType : Γ P.⊢ A → Γ ⊨ A ≡ A
validTerm : Γ P.⊢ a ∷ A → Γ ⊨ a ≡ a ∷ A
validSub : Γ P.⊢ γ ⇒ Δ → Γ ⊨ γ ≡ γ ⇒ Δ
validCtxEq : P.⊢ Γ ≡ⱼ Δ → ⊨ Γ ≡ Δ
validTypeEq : Γ P.⊢ A ≡ⱼ B → Γ ⊨ A ≡ B
validTermEq : Γ P.⊢ a ≡ⱼ b ∷ A → Γ ⊨ a ≡ b ∷ A
validSubEq : Γ P.⊢ γ ≡ⱼ δ ⇒ Δ → Γ ⊨ γ ≡ δ ⇒ Δ

private
  -- The eliminator may have been assigned a new type by cumulativity or conversion.
  elimSub : Δ P.⊢ NatElim A a b c ∷ T → Γ ⊨ γ ≡ γ ⇒ Δ →
    Γ ⊨ NatElim A a b c [ γ ]ₑ ≡ NatElim (A [ lift 𝕠 γ ]ₑ) (a [ γ ]ₑ) (b [ lift 𝕠 (lift 𝕠 γ) ]ₑ) (c [ γ ]ₑ)
      ∷ A [ idₛ ◀ c ]ₑ [ γ ]ₑ

-- validCtx : P.⊢ Γ → ⊨ Γ
validCtx ctx with ctx
...| P.CEmp = ctxValid [] zero ECEmpty ESEmpty PEREnvEmpty
...| P.CExt ⊢Γ Γ⊢A = validCtxExt (validCtx ⊢Γ) (validType Γ⊢A)

-- validType : Γ P.⊢ A → Γ ⊨ A ≡ A
validType (P.tyJdg u Γ⊢A∈u) = u , λ env → asTypes (proj₂ (validTerm Γ⊢A∈u) env)
-- validTypeEq : Γ P.⊢ A ≡ⱼ B → Γ ⊨ A ≡ B
validTypeEq (P.tyEqJdg u Γ⊢A≡B∈u) = u , λ env → asTypes (proj₂ (validTermEq Γ⊢A≡B∈u) env)

-- validTerm : Γ P.⊢ a ∷ A → Γ ⊨ a ≡ a ∷ A
validTerm tm with tm
...| P.TmVarᶻ Γ⊢A = validVarZero (validType Γ⊢A)
...| P.TmVarˢ Γ⊢VarX∷A _ = validVarSuc (validTerm Γ⊢VarX∷A)
...| P.TmPi Γ⊢A∈u₁ Γ◁A⊢B∈u₂ = validPi (validTerm Γ⊢A∈u₁) (validTerm Γ◁A⊢B∈u₂)
...| P.TmLam Γ⊢A Γ◁A⊢b∷B = validLam (validType Γ⊢A) (validTerm Γ◁A⊢b∷B)
...| P.TmApp Γ⊢f∷PiAB Γ⊢a∷A = validApp (validTerm Γ⊢f∷PiAB) (validTerm Γ⊢a∷A)
...| P.TmSig₀ _ = validSig₀
...| P.TmTuple₀ _ = validTuple₀
...| P.TmSig₁ A = validSig₁ (validTerm A)
...| P.TmTuple₁ a = validTuple₁ (validTerm a)
...| P.TmFst₁ _ p = validFst₁ (validTerm p)
...| P.TmSnd₁ _ p = validSnd₁ (validTerm p)
...| P.TmSigma A B = validSigma (validTerm A) (validTerm B)
...| P.TmPair A B a b = validPair (validType A) (validType B) (validTerm a) (validTerm b)
...| P.TmFst _ _ p = validFst (validTerm p)
...| P.TmSnd _ _ p = validSnd (validTerm p)
...| P.TmId A a b = validId (validTerm A) (validTerm a) (validTerm b)
...| P.TmRefl a = validRefl (validTerm a)
...| P.TmJ A a b P d p =
  validJ (validTerm A) (validTerm a) (validTerm b) (validTerm P) (validTerm d) (validTerm p)
...| P.TmNat _ = lsuc univ₀ , λ _ → asTerms natTypes
...| P.TmZero _ = validZero
...| P.TmSucc Γ⊢a∷Nat = validSucc (validTerm Γ⊢a∷Nat)
...| P.TmNatElim Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] Γ⊢c∷Nat =
  validNatElim
    (validType Γ◁ℕ⊢A)
    (validTerm Γ⊢a∷A[id◀Z])
    (validTerm Γ◁ℕ◁A⊢b∷A[drop2◀SVar1])
    (validTerm Γ⊢c∷Nat)
...| P.TmLiftT X = validLift (validTerm X)
...| P.TmQuote t = validQuote (validTerm t)
...| P.TmSplice _ a = validSplice (validTerm a)
...| P.TmU X = validU (validTerm X)
...| P.TmThunk t = validThunk (validTerm t)
...| P.TmForce _ a = validForce (validTerm a)
...| P.TmFree A = validFree (validTerm A)
...| P.TmRet a = validRet (validTerm a)
...| P.TmBind A X t k = validBind (validType A) (validType X) (validTerm t) (validTerm k)
...| P.TmSubst Δ⊢a∷A Γ⊢γ⇒Δ = tmSubst (validTerm Δ⊢a∷A) (validSub Γ⊢γ⇒Δ)
...| P.TmUniv {u = u} _ = lsuc (lsuc u) , λ _ → asTerms (univTypes u)
...| P.TmCum Γ⊢A∈u = validCum (validTerm Γ⊢A∈u)
...| P.TmTyConv Γ⊢a∷A Γ⊢A≡B = validConv (validTerm Γ⊢a∷A) (validTypeEq Γ⊢A≡B)

-- validSub : Γ P.⊢ γ ⇒ Δ → Γ ⊨ γ ≡ γ ⇒ Δ
validSub sb with sb
...| P.SbId _ = sbId
...| P.SbDropˢ Γ⊢dropX⇒Δ _ = sbDrop (validSub Γ⊢dropX⇒Δ)
...| P.SbExt Γ⊢γ⇒Δ Δ⊢A Γ⊢a∷Aγ = sbExt (validSub Γ⊢γ⇒Δ) (validType Δ⊢A) (validTerm Γ⊢a∷Aγ)
...| P.SbComp Δ⊢δ⇒Ξ Γ⊢γ⇒Δ = sbComp (validSub Δ⊢δ⇒Ξ) (validSub Γ⊢γ⇒Δ)
...| P.SbConv Γ⊢γ⇒Δ₁ ⊢Δ₁≡Δ₂ = sbConv (validSub Γ⊢γ⇒Δ₁) (validCtxEq ⊢Δ₁≡Δ₂)

-- validCtxEq : P.⊢ Γ ≡ⱼ Δ → ⊨ Γ ≡ Δ
validCtxEq ctxEq with ctxEq
...| P.CEqEmp = (λ env → env) , (λ env → env)
-- The reverse inclusion starts in Δ. Swap its environments before taking
-- symmetry to get B on the left and A on the right.
...| P.CEqExt ⊢Γ≡Δ _ _ Γ⊢A≡B _ _ Δ⊢A≡B = let
    u , Δ⊨A≡B = validTypeEq Δ⊢A≡B
  in ctxExt (validCtxEq ⊢Γ≡Δ) (validTypeEq Γ⊢A≡B)
       (u , λ ρ~θ → symTypes (Δ⊨A≡B (envSym ρ~θ)))

-- validTermEq : Γ P.⊢ a ≡ⱼ b ∷ A → Γ ⊨ a ≡ b ∷ A
validTermEq tmEq with tmEq
...| P.TmEqSym Γ⊢b≡a∷A = validSym (validTermEq Γ⊢b≡a∷A)
...| P.TmEqTrans Γ⊢a≡b∷A Γ⊢b≡c∷A = validTrans (validTermEq Γ⊢a≡b∷A) (validTermEq Γ⊢b≡c∷A)
-- Congruence
...| P.TmEqLam Γ⊢A Γ◁A⊢a≡b∷B = validLam (validType Γ⊢A) (validTermEq Γ◁A⊢a≡b∷B)
...| P.TmEqPi _ Γ⊢A≡B∈u₁ Γ◁A⊢C≡D∈u₂ = validPi (validTermEq Γ⊢A≡B∈u₁) (validTermEq Γ◁A⊢C≡D∈u₂)
...| P.TmEqApp _ Γ⊢f≡g∷PiAB Γ⊢a≡b∷A = validApp (validTermEq Γ⊢f≡g∷PiAB) (validTermEq Γ⊢a≡b∷A)
...| P.TmEqSig₁ A = validSig₁ (validTermEq A)
...| P.TmEqTuple₁ a = validTuple₁ (validTermEq a)
...| P.TmEqFst₁ _ p = validFst₁ (validTermEq p)
...| P.TmEqSnd₁ _ p = validSnd₁ (validTermEq p)
...| P.TmEqSigma _ A B = validSigma (validTermEq A) (validTermEq B)
...| P.TmEqPair A B a b = validPair (validType A) (validType B) (validTermEq a) (validTermEq b)
...| P.TmEqFst _ _ p = validFst (validTermEq p)
...| P.TmEqSnd _ _ p = validSnd (validTermEq p)
...| P.TmEqId A a b = validId (validTermEq A) (validTermEq a) (validTermEq b)
...| P.TmEqJ A a b P d p =
  validJ (validTermEq A) (validTermEq a) (validTermEq b) (validTermEq P) (validTermEq d) (validTermEq p)
...| P.TmEqSucc Γ⊢a≡b∷Nat = validSucc (validTermEq Γ⊢a≡b∷Nat)
...| P.TmEqNatElim _ Γ◁ℕ⊢A₁≡A₂ Γ⊢a₁≡a₂∷A₁[id◀Z] Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1] Γ⊢c₁≡c₂∷Nat =
  validNatElim
    (validTypeEq Γ◁ℕ⊢A₁≡A₂)
    (validTermEq Γ⊢a₁≡a₂∷A₁[id◀Z])
    (validTermEq Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1])
    (validTermEq Γ⊢c₁≡c₂∷Nat)
...| P.TmEqLiftT X = validLift (validTermEq X)
...| P.TmEqQuote t = validQuote (validTermEq t)
...| P.TmEqSplice _ a = validSplice (validTermEq a)
...| P.TmEqU X = validU (validTermEq X)
...| P.TmEqThunk t = validThunk (validTermEq t)
...| P.TmEqForce _ a = validForce (validTermEq a)
...| P.TmEqFree A = validFree (validTermEq A)
...| P.TmEqRet a = validRet (validTermEq a)
...| P.TmEqBind A X t k = validBind (validTypeEq A) (validTypeEq X) (validTermEq t) (validTermEq k)
...| P.TmEqSubst Δ⊢a≡b∷A Γ⊢γ₁≡γ₂⇒Δ = tmSubst (validTermEq Δ⊢a≡b∷A) (validSubEq Γ⊢γ₁≡γ₂⇒Δ)
...| P.TmEqCum Γ⊢A≡B∈u = validCum (validTermEq Γ⊢A≡B∈u)
...| P.TmEqConv Γ⊢a≡b∷A Γ⊢A≡B = validConv (validTermEq Γ⊢a≡b∷A) (validTypeEq Γ⊢A≡B)
-- Substitution computation
...| P.TmEqSubstId Γ⊢a∷A = tmSubstId (validTerm Γ⊢a∷A)
...| P.TmEqSubstVarExt Δ⊢Var0∷A Γ⊢γ◀a⇒Δ =
  mapRight lookupExt (tmSubst (validTerm Δ⊢Var0∷A) (validSub Γ⊢γ◀a⇒Δ))
...| P.TmEqSubstVarDrop Δ⊢VarX∷A Γ⊢dropY⇒Δ =
  mapRight (λ { (ETmSubst ⟦drop⟧ ⟦Var⟧) → varDrop ⟦drop⟧ ⟦Var⟧ }) (tmSubst (validTerm Δ⊢VarX∷A) (validSub Γ⊢dropY⇒Δ))
...| P.TmEqLamSubst Δ⊢λa∷PiAB Γ⊢γ⇒Δ = lamSubst (validTerm Δ⊢λa∷PiAB) (validSub Γ⊢γ⇒Δ)
...| P.TmEqPiSubst Δ⊢PiAB∈u Γ⊢γ⇒Δ = piSubst (validTerm Δ⊢PiAB∈u) (validSub Γ⊢γ⇒Δ)
...| P.TmEqAppSubst Δ⊢f∙a∷A Γ⊢γ⇒Δ =
  mapRight (λ { (ETmSubst ⟦γ⟧ (ETmApp ⟦f⟧ ⟦a⟧ app)) → ETmApp (ETmSubst ⟦γ⟧ ⟦f⟧) (ETmSubst ⟦γ⟧ ⟦a⟧) app })
           (tmSubst (validTerm Δ⊢f∙a∷A) (validSub Γ⊢γ⇒Δ))
...| P.TmEqSig₀Subst g = lsuc univ₀ , λ e →
  asTerms (related (ETmSubst (runₗ (validSub g e)) ETmSig₀) ETmSig₀ Layer.PERUnivSig₀)
...| P.TmEqTuple₀Subst g = univ₀ , λ e →
  atType sig₀Types (related (ETmSubst (runₗ (validSub g e)) ETmTuple₀) ETmTuple₀ PERNil)
...| P.TmEqSig₁Subst {u = u} A g = lsuc u , λ e → let
    related l r env = validSub g e
    related L R h = asTypes (proj₂ (validTerm A) env)
  in asTerms (related (ETmSubst l (ETmSig₁ L)) (ETmSig₁ (ETmSubst r R)) (Layer.PERUnivSig₁ h))
...| P.TmEqTuple₁Subst a g =
  mapRight (λ { (ETmSubst s (ETmTuple₁ x)) → ETmTuple₁ (ETmSubst s x) })
           (tmSubst (validTuple₁ (validTerm a)) (validSub g))
...| P.TmEqSigmaSubst A B g = sigmaSubst (validSigma (validTerm A) (validTerm B)) (validSub g)
...| P.TmEqPairSubst A B a b g =
  mapRight (λ { (ETmSubst s (ETmPair x y)) → ETmPair (ETmSubst s x) (ETmSubst s y) })
           (tmSubst (validPair (validType A) (validType B) (validTerm a) (validTerm b)) (validSub g))
...| P.TmEqFst₁Subst _ p g =
  mapRight (λ { (ETmSubst s (ETmFst t split)) → ETmFst (ETmSubst s t) split })
           (tmSubst (validFst₁ (validTerm p)) (validSub g))
...| P.TmEqFstSubst _ _ p g =
  mapRight (λ { (ETmSubst s (ETmFst t split)) → ETmFst (ETmSubst s t) split })
           (tmSubst (validFst (validTerm p)) (validSub g))
...| P.TmEqSnd₁Subst _ p g =
  mapRight (λ { (ETmSubst s (ETmSnd t split)) → ETmSnd (ETmSubst s t) split })
           (tmSubst (validSnd₁ (validTerm p)) (validSub g))
...| P.TmEqSndSubst _ _ p g =
  mapRight (λ { (ETmSubst s (ETmSnd t split)) → ETmSnd (ETmSubst s t) split })
           (tmSubst (validSnd (validTerm p)) (validSub g))
...| P.TmEqIdSubst A a b s = idSubst (validTerm A) (validTerm a) (validTerm b) (validSub s)
...| P.TmEqReflSubst a s =
  mapRight (λ { (ETmSubst _ ETmRefl) → ETmRefl }) (tmSubst (validRefl (validTerm a)) (validSub s))
...| P.TmEqJSubst t s = jSubst (validTerm t) (validSub s)
...| P.TmEqNatSubst Γ⊢γ⇒Δ = lsuc univ₀ , λ ρ~θ → let γ~γ = validSub Γ⊢γ⇒Δ ρ~θ
  in asTerms (related (ETmSubst (runₗ γ~γ) ETmNat) ETmNat Layer.PERUnivNat)
...| P.TmEqZeroSubst Γ⊢γ⇒Δ = univ₀ , λ ρ~θ → let γ~γ = validSub Γ⊢γ⇒Δ ρ~θ
  in atType natTypes (related (ETmSubst (runₗ γ~γ) ETmZero) ETmZero PERZero)
...| P.TmEqSuccSubst Δ⊢Sa∷Nat Γ⊢γ⇒Δ = succSubst (validTerm Δ⊢Sa∷Nat) (validSub Γ⊢γ⇒Δ)
...| P.TmEqNatElimSubst Δ⊢elim∷Ac Γ⊢γ⇒Δ = elimSub Δ⊢elim∷Ac (validSub Γ⊢γ⇒Δ)
...| P.TmEqLiftTSubst {u = u} X g = lsuc u , λ e → let
    related l r env = validSub g e
    related L R h = asTypes (proj₂ (validTerm X) env)
  in asTerms (related (ETmSubst l (ETmLift L)) (ETmLift (ETmSubst r R)) (Layer.PERUnivLift h))
...| P.TmEqQuoteSubst t g =
  mapRight (λ { (ETmSubst s (ETmQuote x)) → ETmQuote (ETmSubst s x) })
           (tmSubst (validQuote (validTerm t)) (validSub g))
...| P.TmEqSpliceSubst _ a g =
  mapRight (λ { (ETmSubst s (ETmSplice x f)) → ETmSplice (ETmSubst s x) f })
           (tmSubst (validSplice (validTerm a)) (validSub g))
...| P.TmEqThunkTySubst {u = u} X g = lsuc u , λ e → let
    related l r env = validSub g e
    related L R h = asTypes (proj₂ (validTerm X) env)
  in asTerms (related (ETmSubst l (ETmU L)) (ETmU (ETmSubst r R)) (Layer.PERU h))
...| P.TmEqThunkSubst t g =
  mapRight (λ { (ETmSubst s (ETmThunk x)) → ETmThunk (ETmSubst s x) })
           (tmSubst (validThunk (validTerm t)) (validSub g))
...| P.TmEqForceSubst _ a g =
  mapRight (λ { (ETmSubst s (ETmForce x f)) → ETmForce (ETmSubst s x) f })
           (tmSubst (validForce (validTerm a)) (validSub g))
...| P.TmEqFreeSubst {u = u} A g = lsuc u , λ e → let
    related l r env = validSub g e
    related L R h = asTypes (proj₂ (validTerm A) env)
  in asTerms (related (ETmSubst l (ETmFree L)) (ETmFree (ETmSubst r R)) (Layer.PERF h))
...| P.TmEqRetSubst a g =
  mapRight (λ { (ETmSubst s (ETmRet x)) → ETmRet (ETmSubst s x) })
           (tmSubst (validRet (validTerm a)) (validSub g))
...| P.TmEqBindSubst A X t k g =
  mapRight (λ { (ETmSubst s (ETmBindRet a f r)) → ETmBindRet (ETmSubst s a) (ETmSubst s f) r
              ; (ETmSubst s (ETmBindN a d x f)) →
                  ETmBindN (ETmSubst s a) (ETmSubst s d) (ETmSubst s x) (ETmSubst s f) })
           (tmSubst (validBind (validType A) (validType X) (validTerm t) (validTerm k)) (validSub g))
...| P.TmEqSubstSubst Ξ⊢a∷A Δ⊢δ⇒Ξ Γ⊢γ⇒Δ =
  tmSubstSubst (validTerm Ξ⊢a∷A) (validSub Δ⊢δ⇒Ξ) (validSub Γ⊢γ⇒Δ)
...| P.TmEqUSubst {u = univ i} Γ⊢γ⇒Δ = lsuc (lsuc (univ i)) , λ ρ~θ → let γ~γ = validSub Γ⊢γ⇒Δ ρ~θ
  in asTerms (related (ETmSubst (runₗ γ~γ) ETmUniv) ETmUniv (universeCode i))
-- β rules
...| P.TmEqPiBeta Γ⊢A Γ◁A⊢b∷B Γ⊢a∷A = piBeta (validType Γ⊢A) (validTerm Γ◁A⊢b∷B) (validTerm Γ⊢a∷A)
...| P.TmEqFst₁Beta a =
  mapRight (λ { (ETmFst (ETmTuple₁ x) ESingle) → x }) (validFst₁ (validTuple₁ (validTerm a)))
...| P.TmEqSnd₁Beta a =
  mapRight (λ { (ETmSnd (ETmTuple₁ _) ESingle) → ETmTuple₀ }) (validSnd₁ (validTuple₁ (validTerm a)))
...| P.TmEqFstBeta A B a b =
  mapRight (λ { (ETmFst (ETmPair x _) EPair) → x })
           (validFst (validPair (validType A) (validType B) (validTerm a) (validTerm b)))
...| P.TmEqSndBeta _ _ a b = sndBeta (validTerm a) (validTerm b)
...| P.TmEqSig₁Eta _ p = sig₁Eta (validTerm p)
...| P.TmEqSigmaEta _ _ p = sigmaEta (validTerm p)
...| P.TmEqIdBeta A a P d = jBeta (validTerm A) (validTerm a) (validTerm P) (validTerm d)
...| P.TmEqNatElimZero Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] =
  natBetaZero (validType Γ◁ℕ⊢A) (validTerm Γ⊢a∷A[id◀Z]) (validTerm Γ◁ℕ◁A⊢b∷A[drop2◀SVar1])
...| P.TmEqNatElimSucc Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] Γ⊢c∷Nat =
  natBetaSucc
    (validType Γ◁ℕ⊢A)
    (validTerm Γ⊢a∷A[id◀Z])
    (validTerm Γ◁ℕ◁A⊢b∷A[drop2◀SVar1])
    (validTerm Γ⊢c∷Nat)
...| P.TmEqSpliceBeta t =
  mapRight (λ { (ETmSplice (ETmQuote x) ESplice) → x }) (validSplice (validQuote (validTerm t)))
...| P.TmEqForceBeta t =
  mapRight (λ { (ETmForce (ETmThunk x) EForce) → x }) (validForce (validThunk (validTerm t)))
...| P.TmEqBindBeta A X a k =
  mapRight (λ { (ETmBindRet (ETmRet x) f r) → ETmApp f x r })
           (validBind (validType A) (validType X) (validRet (validTerm a)) (validTerm k))
...| P.TmEqUEta _ a = uEta (validTerm a)
-- Π-η
...| P.TmEqPiEta Γ⊢f∷PiAB = piEta (validTerm Γ⊢f∷PiAB)

-- elimSub : Δ P.⊢ NatElim A a b c ∷ T → Γ ⊨ γ ≡ γ ⇒ Δ →
--   Γ ⊨ NatElim A a b c [ γ ]ₑ ≡ NatElim (A [ lift 𝕠 γ ]ₑ) (a [ γ ]ₑ) (b [ lift 𝕠 (lift 𝕠 γ) ]ₑ) (c [ γ ]ₑ)
--     ∷ A [ idₛ ◀ c ]ₑ [ γ ]ₑ
elimSub (P.TmNatElim Δ◁ℕ⊢A Δ⊢a∷A[id◀Z] Δ◁ℕ◁A⊢b∷A[drop2◀SVar1] Δ⊢c∷Nat) Γ⊨γ⇒Δ =
  natElimSubst
    (validType Δ◁ℕ⊢A)
    (validTerm Δ⊢a∷A[id◀Z])
    (validTerm Δ◁ℕ◁A⊢b∷A[drop2◀SVar1])
    (validTerm Δ⊢c∷Nat)
    Γ⊨γ⇒Δ
elimSub (P.TmCum Δ⊢elim∈u) = elimSub Δ⊢elim∈u
elimSub (P.TmTyConv Δ⊢elim∷T _) = elimSub Δ⊢elim∷T

-- validSubEq : Γ P.⊢ γ ≡ⱼ δ ⇒ Δ → Γ ⊨ γ ≡ δ ⇒ Δ
validSubEq sbEq with sbEq
...| P.SbEqSym Γ⊢γ₂≡γ₁⇒Δ = sbSym (validSubEq Γ⊢γ₂≡γ₁⇒Δ)
...| P.SbEqTrans Γ⊢γ₁≡γ₂⇒Δ Γ⊢γ₂≡γ₃⇒Δ = sbTrans (validSubEq Γ⊢γ₁≡γ₂⇒Δ) (validSubEq Γ⊢γ₂≡γ₃⇒Δ)
...| P.SbEqExt Γ⊢γ₁≡γ₂⇒Δ Δ⊢A Γ⊢a≡b∷Aγ₁ =
  sbExt (validSubEq Γ⊢γ₁≡γ₂⇒Δ) (validType Δ⊢A) (validTermEq Γ⊢a≡b∷Aγ₁)
...| P.SbEqComp Δ⊢δ₁≡δ₂⇒Ξ Γ⊢γ₁≡γ₂⇒Δ = sbComp (validSubEq Δ⊢δ₁≡δ₂⇒Ξ) (validSubEq Γ⊢γ₁≡γ₂⇒Δ)
...| P.SbEqConv Γ⊢γ₁≡γ₂⇒Δ₁ ⊢Δ₁≡Δ₂ = sbConv (validSubEq Γ⊢γ₁≡γ₂⇒Δ₁) (validCtxEq ⊢Δ₁≡Δ₂)
...| P.SbEqCompAssoc Ξ⊢ξ⇒Θ Δ⊢δ⇒Ξ Γ⊢γ⇒Δ =
  sbAssoc (validSub Ξ⊢ξ⇒Θ) (validSub Δ⊢δ⇒Ξ) (validSub Γ⊢γ⇒Δ)
...| P.SbEqIdₗ Δ⊢id⇒Ξ Γ⊢γ⇒Δ = sbIdₗ (validSub Δ⊢id⇒Ξ) (validSub Γ⊢γ⇒Δ)
...| P.SbEqIdᵣ Δ⊢γ⇒Ξ Γ⊢id⇒Δ = sbIdᵣ (validSub Δ⊢γ⇒Ξ) (validSub Γ⊢id⇒Δ)
...| P.SbEqExtVar Γ⊢Var0∷A = sbExtVar (validTerm Γ⊢Var0∷A)
...| P.SbEqDropExt Δ⊢drop1⇒Ξ Γ⊢γ◀a⇒Δ = sbDropExt (validSub Δ⊢drop1⇒Ξ) (validSub Γ⊢γ◀a⇒Δ)
...| P.SbEqDropComp Δ⊢dropX⇒Ξ Γ⊢drop1⇒Δ = sbDropComp (validSub Δ⊢dropX⇒Ξ) (validSub Γ⊢drop1⇒Δ)
...| P.SbEqExtComp Δ⊢δ◀a⇒Ξ Γ⊢γ⇒Δ = sbExtComp (validSub Δ⊢δ◀a⇒Ξ) (validSub Γ⊢γ⇒Δ)
