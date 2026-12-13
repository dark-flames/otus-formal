{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Fundamental where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
import Otus.TwoLevel.Syntax.Typed.Presupposition.Base as P
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Erase
open import Otus.TwoLevel.Semantics.Soundness.Environment
open import Otus.TwoLevel.Semantics.Soundness.Conversion
open import Otus.TwoLevel.Semantics.Soundness.Rules.Nat
open import Otus.TwoLevel.Semantics.Soundness.Rules.Subst
open import Otus.TwoLevel.Semantics.Soundness.Rules.Universe
open import Otus.TwoLevel.Semantics.Soundness.Rules.Sigma
open import Otus.TwoLevel.Semantics.Soundness.Rules.Id
open import Otus.TwoLevel.Semantics.Soundness.Rules.J
open import Otus.TwoLevel.Semantics.Soundness.Rules.Bridge
open import Otus.TwoLevel.Semantics.Soundness.Rules.Pi

open import Otus.TwoLevel.Semantics.Soundness.Rules.Adjunction

open Product

private
  variable
    π : Arrow _ _
    Γ Δ : Context
    A B a b c X : Tm _
    γ δ : Substitution

  leftTm : Γ P.⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ∷ A
  leftTm Γ⊢a≡b∷A = proj₁ (tmEqWf (tmEqErase Γ⊢a≡b∷A))

  leftSb : Γ P.⊢ γ ≡ⱼ δ ⇒ Δ → Γ ⊢ γ ⇒ Δ
  leftSb Γ⊢γ≡δ⇒Δ = proj₁ (sbEqWf (sbEqErase Γ⊢γ≡δ⇒Δ))

  PiParts : ∀ {ι s} → Context → Entry ι → Tm s → Set
  PiParts Γ A B = ValidType Γ A × ValidType (Γ ◁ A) B

fundCtx : P.⊢ Γ → ValidCtx Γ
fundType : Γ P.⊢ A → ValidType Γ A
fundTerm : Γ P.⊢ a ∷ A → ValidTerm Γ a A
fundSub : Γ P.⊢ γ ⇒ Δ → ValidSub Γ γ Δ

private
  -- Conversion can give a function its Π type. Recover the domain and
  -- codomain interpretations from the actual formation or equality premises.
  assignedPi : Γ P.⊢ a ∷ Pi π A B → PiParts Γ A B
  formedPi : Γ P.⊢ Pi π A B ∷ X → PiParts Γ A B
  leftPi : Γ P.⊢ Pi π A B ≡ⱼ a ∷ X → PiParts Γ A B
  rightPi : Γ P.⊢ a ≡ⱼ Pi π A B ∷ X → PiParts Γ A B
  extPi : Γ P.⊢ γ ◀ Pi object A B ⇒ Δ → PiParts Γ A B
  fundEq : Γ P.⊢ a ≡ⱼ b ∷ A → ValidTerm Γ a A
  fundSbEq : Γ P.⊢ γ ≡ⱼ δ ⇒ Δ → ValidSub Γ γ Δ

  fundTmSubst : Δ P.⊢ a ∷ A → Γ P.⊢ γ ⇒ Δ → ValidTerm Γ (a [ γ ]ₑ) (A [ γ ]ₑ)
  fundSbComp : ∀ {Ξ} → Δ P.⊢ δ ⇒ Ξ → Γ P.⊢ γ ⇒ Δ → ValidSub Γ (δ ∘ γ) Ξ

-- fundCtx : P.⊢ Γ → ValidCtx Γ
fundCtx ctx with ctx
...| P.CEmp = empty
...| P.CExt ⊢Γ Γ⊢A = extend (fundCtx ⊢Γ) (tyErase Γ⊢A) (fundType Γ⊢A)

-- fundType : Γ P.⊢ A → ValidType Γ A
fundType (P.tyJdg u Γ⊢A∈u) = decode (fundTerm Γ⊢A∈u)

-- fundTerm : Γ P.⊢ a ∷ A → ValidTerm Γ a A
fundTerm tm with tm
...| P.TmVarᶻ Γ⊢A = varZero (tyErase Γ⊢A)
...| P.TmVarˢ Γ⊢VarX∷A Γ⊢B = varSuc (tmErase Γ⊢VarX∷A) (tyErase Γ⊢B) (fundTerm Γ⊢VarX∷A)
...| P.TmPi Γ⊢A∈u₁ Γ◁A⊢B∈u₂ =
  piTerm (tmErase Γ⊢A∈u₁) (tmErase Γ◁A⊢B∈u₂) (fundTerm Γ⊢A∈u₁) (fundTerm Γ◁A⊢B∈u₂)
...| P.TmLam Γ⊢A Γ◁A⊢b∷B =
  lamTerm (tyErase Γ⊢A) (tmErase Γ◁A⊢b∷B) (fundType Γ⊢A) (fundTerm Γ◁A⊢b∷B)
-- The application rule needs the codomain in Γ ◁ A. assignedPi recovers
-- it even when conversion gave f its Π type.
...| P.TmApp Γ⊢f∷PiAB Γ⊢a∷A =
  appTerm
    (tmErase Γ⊢f∷PiAB)
    (tmErase Γ⊢a∷A)
    (proj₂ (assignedPi Γ⊢f∷PiAB))
    (fundTerm Γ⊢f∷PiAB)
    (fundTerm Γ⊢a∷A)
...| P.TmSig₀ _ = sig₀Term
...| P.TmTuple₀ _ = tuple₀Term
...| P.TmSig₁ A = sig₁Term (tmErase A) (fundTerm A)
...| P.TmTuple₁ a = tuple₁Term (tmErase a) (fundTerm a)
...| P.TmFst₁ A p = fst₁Term (tyErase A) (tmErase p) (fundType A) (fundTerm p)
...| P.TmSnd₁ A p = equalTerm (TmEqSym (lastTail (tyErase A) (tmErase p))) tuple₀Term
...| P.TmSigma A B = sigmaTerm (tmErase A) (tmErase B) (fundTerm A) (fundTerm B)
...| P.TmPair A B a b = pairTerm (tyErase A) (tyErase B) (tmErase a) (tmErase b)
  (fundType A) (fundType B) (fundTerm a) (fundTerm b)
...| P.TmFst A B p = fstTerm (tyErase A) (tyErase B) (tmErase p) (fundType A) (fundTerm p)
...| P.TmSnd A B p = sndTerm (tyErase A) (tyErase B) (tmErase p) (fundType A) (fundType B) (fundTerm p)
...| P.TmId A a b = idTerm (tmErase A) (tmErase a) (tmErase b) (fundTerm A) (fundTerm a) (fundTerm b)
...| P.TmRefl a = reflTerm (tmErase a) (fundTerm a)
...| P.TmJ A a b P d p = PathInduction.term
  (tmErase A) (tmErase a) (tmErase b) (tmErase P) (tmErase d) (tmErase p)
  (fundTerm A) (fundTerm a) (fundTerm b) (fundTerm P) (fundTerm d) (fundTerm p)
...| P.TmNat _ = natTerm
...| P.TmZero _ = zeroTerm
...| P.TmSucc Γ⊢a∷Nat = succTerm (tmErase Γ⊢a∷Nat) (fundTerm Γ⊢a∷Nat)
...| P.TmNatElim Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] Γ⊢c∷Nat =
  natElimTerm
    (tyErase Γ◁ℕ⊢A) (tmErase Γ⊢a∷A[id◀Z]) (tmErase Γ◁ℕ◁A⊢b∷A[drop2◀SVar1]) (tmErase Γ⊢c∷Nat)
    (fundType Γ◁ℕ⊢A) (fundTerm Γ⊢a∷A[id◀Z]) (fundTerm Γ◁ℕ◁A⊢b∷A[drop2◀SVar1]) (fundTerm Γ⊢c∷Nat)
...| P.TmLiftT X = liftTerm (tmErase X) (fundTerm X)
...| P.TmQuote t = quotationTerm (tmErase t) (fundTerm t)
...| P.TmSplice X a = spliceTerm (tyErase X) (tmErase a) (fundType X) (fundTerm a)
...| P.TmU X = uTerm (tmErase X) (fundTerm X)
...| P.TmThunk t = thunkTerm (tmErase t) (fundTerm t)
...| P.TmForce X a = forceTerm (tyErase X) (tmErase a) (fundType X) (fundTerm a)
...| P.TmFree A = freeTerm (tmErase A) (fundTerm A)
...| P.TmRet a = retTerm (tmErase a) (fundTerm a)
...| P.TmBind A X t k = bindTerm (tyErase A) (tyErase X) (tmErase t) (tmErase k)
  (fundType A) (fundType X) (fundTerm t) (fundTerm k)
...| P.TmSubst Δ⊢a∷A Γ⊢γ⇒Δ =
  fundTmSubst Δ⊢a∷A Γ⊢γ⇒Δ
...| P.TmUniv {u = u} _ = universeTerm u
...| P.TmCum Γ⊢A∈u = cumTerm (fundTerm Γ⊢A∈u)
...| P.TmTyConv Γ⊢a∷A Γ⊢A≡B = convertTerm (tyEqErase Γ⊢A≡B) (fundTerm Γ⊢a∷A)

-- fundSub : Γ P.⊢ γ ⇒ Δ → ValidSub Γ γ Δ
fundSub sb with sb
...| P.SbId _ = subId
...| P.SbDropˢ Γ⊢dropX⇒Δ Γ⊢A = subDrop (sbErase Γ⊢dropX⇒Δ) (tyErase Γ⊢A) (fundSub Γ⊢dropX⇒Δ)
...| P.SbExt Γ⊢γ⇒Δ Δ⊢A Γ⊢a∷Aγ =
  subExt (sbErase Γ⊢γ⇒Δ) (tyErase Δ⊢A) (tmErase Γ⊢a∷Aγ) (fundSub Γ⊢γ⇒Δ) (fundTerm Γ⊢a∷Aγ)
...| P.SbComp Δ⊢δ⇒Ξ Γ⊢γ⇒Δ =
  fundSbComp Δ⊢δ⇒Ξ Γ⊢γ⇒Δ
...| P.SbConv Γ⊢γ⇒Δ₁ ⊢Δ₁≡Δ₂ = λ env → let
    θ , ⟦γ⟧⇝θ , Δ₁~θ = fundSub Γ⊢γ⇒Δ₁ env
  in θ , ⟦γ⟧⇝θ , envConvert (ctxEqErase ⊢Δ₁≡Δ₂) Δ₁~θ

-- fundTmSubst : Δ P.⊢ a ∷ A → Γ P.⊢ γ ⇒ Δ → ValidTerm Γ (a [ γ ]ₑ) (A [ γ ]ₑ)
fundTmSubst Δ⊢a∷A Γ⊢γ⇒Δ =
  termSub (tmErase Δ⊢a∷A) (sbErase Γ⊢γ⇒Δ) (fundTerm Δ⊢a∷A) (fundSub Γ⊢γ⇒Δ)

-- fundSbComp : ∀ {Ξ} → Δ P.⊢ δ ⇒ Ξ → Γ P.⊢ γ ⇒ Δ → ValidSub Γ (δ ∘ γ) Ξ
fundSbComp Δ⊢δ⇒Ξ Γ⊢γ⇒Δ =
  subComp (sbErase Δ⊢δ⇒Ξ) (sbErase Γ⊢γ⇒Δ) (fundSub Δ⊢δ⇒Ξ) (fundSub Γ⊢γ⇒Δ)

-- assignedPi : Γ P.⊢ a ∷ Pi π A B → PiParts Γ A B
assignedPi (P.TmFst₁ (P.tyJdg _ A) _) = formedPi A
assignedPi (P.TmFst (P.tyJdg _ A) _ _) = formedPi A
assignedPi (P.TmSplice (P.tyJdg _ A) _) = formedPi A
assignedPi (P.TmForce (P.tyJdg _ X) _) = formedPi X
assignedPi (P.TmBind _ (P.tyJdg _ X) _ _) = formedPi X
assignedPi (P.TmLam Γ⊢A Γ◁A⊢b∷B) = fundType Γ⊢A , typeOf (fundTerm Γ◁A⊢b∷B)
assignedPi (P.TmTyConv _ (P.tyEqJdg _ Γ⊢T≡PiAB∈u)) = rightPi Γ⊢T≡PiAB∈u

-- formedPi : Γ P.⊢ Pi π A B ∷ X → PiParts Γ A B
formedPi (P.TmPi Γ⊢A∈u₁ Γ◁A⊢B∈u₂) = decode (fundTerm Γ⊢A∈u₁) , decode (fundTerm Γ◁A⊢B∈u₂)
formedPi (P.TmCum Γ⊢PiAB∈u) = formedPi Γ⊢PiAB∈u
formedPi (P.TmTyConv Γ⊢PiAB∷T _) = formedPi Γ⊢PiAB∷T

extPi (P.SbExt _ _ t) = formedPi t
extPi (P.SbConv s _) = extPi s

-- leftPi : Γ P.⊢ Pi π A B ≡ⱼ a ∷ X → PiParts Γ A B
leftPi (P.TmEqSym Γ⊢b≡a∷A) = rightPi Γ⊢b≡a∷A
leftPi (P.TmEqTrans Γ⊢a≡b∷A _) = leftPi Γ⊢a≡b∷A
leftPi (P.TmEqPi _ Γ⊢A≡B∈u₁ Γ◁A⊢C≡D∈u₂) = decode (fundEq Γ⊢A≡B∈u₁) , decode (fundEq Γ◁A⊢C≡D∈u₂)
leftPi (P.TmEqCum Γ⊢A≡B∈u) = leftPi Γ⊢A≡B∈u
leftPi (P.TmEqConv Γ⊢a≡b∷A _) = leftPi Γ⊢a≡b∷A
leftPi (P.TmEqSig₁Eta _ p) = formedPi p
leftPi (P.TmEqSigmaEta _ _ p) = formedPi p
leftPi (P.TmEqPiEta Γ⊢f∷PiAB) = formedPi Γ⊢f∷PiAB

-- rightPi : Γ P.⊢ a ≡ⱼ Pi π A B ∷ X → PiParts Γ A B
rightPi (P.TmEqSym Γ⊢b≡a∷A) = leftPi Γ⊢b≡a∷A
rightPi (P.TmEqTrans _ Γ⊢b≡c∷A) = rightPi Γ⊢b≡c∷A
-- The premise relates the codomains in Γ ◁ A. To use D as the right Π
-- codomain, contextType moves its validity to Γ ◁ B using Γ ⊢ A ≡ⱼ B.
rightPi (P.TmEqPi _ Γ⊢A≡B∈u₁ Γ◁A⊢C≡D∈u₂) = let
    Γ⊢A≡B = tyEqRussel (tmEqErase Γ⊢A≡B∈u₁)
    Γ⊢A , Γ⊢B = tyEqWf Γ⊢A≡B
    ⊢Γ◁A≡Γ◁B = ctxEqExt₂ (tyWfCtx Γ⊢A) Γ⊢A Γ⊢B Γ⊢A≡B
    Γ⊨B = decode (equalTerm (tmEqErase Γ⊢A≡B∈u₁) (fundEq Γ⊢A≡B∈u₁))
    Γ◁A⊨D = decode (equalTerm (tmEqErase Γ◁A⊢C≡D∈u₂) (fundEq Γ◁A⊢C≡D∈u₂))
  in Γ⊨B , contextType ⊢Γ◁A≡Γ◁B Γ◁A⊨D
rightPi (P.TmEqCum Γ⊢A≡B∈u) = rightPi Γ⊢A≡B∈u
rightPi (P.TmEqConv Γ⊢a≡b∷A _) = rightPi Γ⊢a≡b∷A
rightPi (P.TmEqSubstId Γ⊢a∷A) = formedPi Γ⊢a∷A
rightPi (P.TmEqPiSubst Δ⊢PiAB∈u Γ⊢γ⇒Δ) = let
    Δ⊢A , Δ◁A⊢B = piTyInversion (tyRussel (tmErase Δ⊢PiAB∈u))
    Δ⊨A , Δ◁A⊨B = formedPi Δ⊢PiAB∈u
    Γ⊢γ⇒Δ′ = sbErase Γ⊢γ⇒Δ
    Γ⊨γ⇒Δ = fundSub Γ⊢γ⇒Δ
  in typeSub Δ⊢A Γ⊢γ⇒Δ′ Δ⊨A Γ⊨γ⇒Δ ,
     typeSub Δ◁A⊢B (liftSb Γ⊢γ⇒Δ′ Δ⊢A) Δ◁A⊨B (subLift Γ⊢γ⇒Δ′ Δ⊢A Γ⊨γ⇒Δ Δ⊨A)
rightPi {π = object} (P.TmEqSubstVarExt _ g) = extPi g
rightPi (P.TmEqFst₁Beta a) = formedPi a
rightPi (P.TmEqFstBeta _ _ a _) = formedPi a
rightPi (P.TmEqSndBeta _ _ _ b) = formedPi b
rightPi (P.TmEqNatElimZero _ Γ⊢a∷A[id◀Z] _) = formedPi Γ⊢a∷A[id◀Z]
rightPi (P.TmEqSpliceBeta r) = formedPi r
rightPi (P.TmEqIdBeta _ _ _ d) = formedPi d
rightPi (P.TmEqForceBeta t) = formedPi t

-- fundEq : Γ P.⊢ a ≡ⱼ b ∷ A → ValidTerm Γ a A
fundEq tmEq with tmEq
-- In the premise b ≡ a the induction hypothesis realizes b.
-- equalTerm transports that validity across the equality to a.
...| P.TmEqSym Γ⊢b≡a∷A = equalTerm (tmEqErase Γ⊢b≡a∷A) (fundEq Γ⊢b≡a∷A)
...| P.TmEqTrans Γ⊢a≡b∷A _ = fundEq Γ⊢a≡b∷A
-- Congruence
...| P.TmEqLam Γ⊢A Γ◁A⊢a≡b∷B =
  lamTerm (tyErase Γ⊢A) (leftTm Γ◁A⊢a≡b∷B) (fundType Γ⊢A) (fundEq Γ◁A⊢a≡b∷B)
...| P.TmEqPi _ Γ⊢A≡B∈u₁ Γ◁A⊢C≡D∈u₂ =
  piTerm (leftTm Γ⊢A≡B∈u₁) (leftTm Γ◁A⊢C≡D∈u₂) (fundEq Γ⊢A≡B∈u₁) (fundEq Γ◁A⊢C≡D∈u₂)
...| P.TmEqApp (P.tyJdg _ Γ⊢PiAB∈u) Γ⊢f≡g∷PiAB Γ⊢a≡b∷A =
  appTerm
    (leftTm Γ⊢f≡g∷PiAB)
    (leftTm Γ⊢a≡b∷A)
    (proj₂ (formedPi Γ⊢PiAB∈u))
    (fundEq Γ⊢f≡g∷PiAB)
    (fundEq Γ⊢a≡b∷A)
...| P.TmEqSig₁ A = sig₁Term (leftTm A) (fundEq A)
...| P.TmEqTuple₁ a = tuple₁Term (leftTm a) (fundEq a)
...| P.TmEqFst₁ A p = fst₁Term (tyErase A) (leftTm p) (fundType A) (fundEq p)
...| P.TmEqSnd₁ A p = equalTerm (TmEqSym (lastTail (tyErase A) (leftTm p))) tuple₀Term
...| P.TmEqSigma _ A B = sigmaTerm (leftTm A) (leftTm B) (fundEq A) (fundEq B)
...| P.TmEqPair A B a b = pairTerm (tyErase A) (tyErase B) (leftTm a) (leftTm b)
  (fundType A) (fundType B) (fundEq a) (fundEq b)
...| P.TmEqFst A B p = fstTerm (tyErase A) (tyErase B) (leftTm p) (fundType A) (fundEq p)
...| P.TmEqSnd A B p = sndTerm (tyErase A) (tyErase B) (leftTm p) (fundType A) (fundType B) (fundEq p)
...| P.TmEqId A a b = idTerm (leftTm A) (leftTm a) (leftTm b) (fundEq A) (fundEq a) (fundEq b)
...| P.TmEqJ A a b P d p = PathInduction.term
  (leftTm A) (leftTm a) (leftTm b) (leftTm P) (leftTm d) (leftTm p)
  (fundEq A) (fundEq a) (fundEq b) (fundEq P) (fundEq d) (fundEq p)
...| P.TmEqSucc Γ⊢a≡b∷Nat = succTerm (leftTm Γ⊢a≡b∷Nat) (fundEq Γ⊢a≡b∷Nat)
...| P.TmEqNatElim Γ◁ℕ⊢A₁ _ Γ⊢a₁≡a₂∷A₁[id◀Z] Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1] Γ⊢c₁≡c₂∷Nat =
  natElimTerm
    (tyErase Γ◁ℕ⊢A₁) (leftTm Γ⊢a₁≡a₂∷A₁[id◀Z]) (leftTm Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1]) (leftTm Γ⊢c₁≡c₂∷Nat)
    (fundType Γ◁ℕ⊢A₁) (fundEq Γ⊢a₁≡a₂∷A₁[id◀Z]) (fundEq Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1]) (fundEq Γ⊢c₁≡c₂∷Nat)
...| P.TmEqLiftT X = liftTerm (leftTm X) (fundEq X)
...| P.TmEqQuote t = quotationTerm (leftTm t) (fundEq t)
...| P.TmEqSplice X a = spliceTerm (tyErase X) (leftTm a) (fundType X) (fundEq a)
...| P.TmEqU X = uTerm (leftTm X) (fundEq X)
...| P.TmEqThunk t = thunkTerm (leftTm t) (fundEq t)
...| P.TmEqForce X a = forceTerm (tyErase X) (leftTm a) (fundType X) (fundEq a)
...| P.TmEqFree A = freeTerm (leftTm A) (fundEq A)
...| P.TmEqRet a = retTerm (leftTm a) (fundEq a)
...| P.TmEqBind (P.tyEqJdg _ A) (P.tyEqJdg _ X) t k =
  bindTerm (tyRussel (leftTm A)) (tyRussel (leftTm X)) (leftTm t) (leftTm k)
    (decode (fundEq A)) (decode (fundEq X)) (fundEq t) (fundEq k)
...| P.TmEqSubst Δ⊢a≡b∷A Γ⊢γ₁≡γ₂⇒Δ =
  termSub (leftTm Δ⊢a≡b∷A) (leftSb Γ⊢γ₁≡γ₂⇒Δ) (fundEq Δ⊢a≡b∷A) (fundSbEq Γ⊢γ₁≡γ₂⇒Δ)
...| P.TmEqCum Γ⊢A≡B∈u = cumTerm (fundEq Γ⊢A≡B∈u)
...| P.TmEqConv Γ⊢a≡b∷A Γ⊢A≡B = convertTerm (tyEqErase Γ⊢A≡B) (fundEq Γ⊢a≡b∷A)
-- Substitution computation
...| Γ⊢a[id]≡a@(P.TmEqSubstId Γ⊢a∷A) = equalTerm (TmEqSym (tmEqErase Γ⊢a[id]≡a)) (fundTerm Γ⊢a∷A)
...| P.TmEqSubstVarExt Δ⊢Var0∷A Γ⊢γ◀a⇒Δ =
  fundTmSubst Δ⊢Var0∷A Γ⊢γ◀a⇒Δ
...| P.TmEqSubstVarDrop Δ⊢VarX∷A Γ⊢dropY⇒Δ =
  fundTmSubst Δ⊢VarX∷A Γ⊢dropY⇒Δ
...| P.TmEqLamSubst Δ⊢λa∷PiAB Γ⊢γ⇒Δ =
  fundTmSubst Δ⊢λa∷PiAB Γ⊢γ⇒Δ
...| P.TmEqPiSubst Δ⊢PiAB∈u Γ⊢γ⇒Δ =
  convertTerm
    (tyEqUSubst (sbErase Γ⊢γ⇒Δ))
    (fundTmSubst Δ⊢PiAB∈u Γ⊢γ⇒Δ)
...| P.TmEqAppSubst Δ⊢f∙a∷A Γ⊢γ⇒Δ =
  fundTmSubst Δ⊢f∙a∷A Γ⊢γ⇒Δ
...| eq@(P.TmEqSig₀Subst _) = equalTerm (TmEqSym (tmEqErase eq)) sig₀Term
...| eq@(P.TmEqTuple₀Subst _) = equalTerm (TmEqSym (tmEqErase eq)) tuple₀Term
...| P.TmEqSig₁Subst A g = convertTerm (tyEqUSubst (sbErase g))
  (termSub (TmSig₁ (tmErase A)) (sbErase g) (sig₁Term (tmErase A) (fundTerm A)) (fundSub g))
...| P.TmEqTuple₁Subst a g =
  termSub (TmTuple₁ (tmErase a)) (sbErase g) (tuple₁Term (tmErase a) (fundTerm a)) (fundSub g)
...| P.TmEqSigmaSubst A B g = let
    ty = TmSigma (tmErase A) (tmErase B)
    v = sigmaTerm (tmErase A) (tmErase B) (fundTerm A) (fundTerm B)
  in convertTerm (tyEqUSubst (sbErase g)) (termSub ty (sbErase g) v (fundSub g))
...| P.TmEqPairSubst A B a b g = let
    pair = TmPair (tyErase A) (tyErase B) (tmErase a) (tmErase b)
    v = pairTerm (tyErase A) (tyErase B) (tmErase a) (tmErase b)
                 (fundType A) (fundType B) (fundTerm a) (fundTerm b)
  in termSub pair (sbErase g) v (fundSub g)
...| P.TmEqFst₁Subst A p g = let
    v = fst₁Term (tyErase A) (tmErase p) (fundType A) (fundTerm p)
  in termSub (TmFst₁ (tyErase A) (tmErase p)) (sbErase g) v (fundSub g)
...| P.TmEqSnd₁Subst A p g = let
    v = equalTerm (TmEqSym (lastTail (tyErase A) (tmErase p))) tuple₀Term
  in termSub (TmSnd₁ (tyErase A) (tmErase p)) (sbErase g) v (fundSub g)
...| P.TmEqFstSubst A B p g = let
    v = fstTerm (tyErase A) (tyErase B) (tmErase p) (fundType A) (fundTerm p)
  in termSub (TmFst (tyErase A) (tyErase B) (tmErase p)) (sbErase g) v (fundSub g)
...| P.TmEqSndSubst A B p g = let
    v = sndTerm (tyErase A) (tyErase B) (tmErase p) (fundType A) (fundType B) (fundTerm p)
  in termSub (TmSnd (tyErase A) (tyErase B) (tmErase p)) (sbErase g) v (fundSub g)
...| P.TmEqIdSubst A a b s = let
    id = TmId (tmErase A) (tmErase a) (tmErase b)
    valid = idTerm (tmErase A) (tmErase a) (tmErase b) (fundTerm A) (fundTerm a) (fundTerm b)
  in convertTerm (tyEqUSubst (sbErase s)) (termSub id (sbErase s) valid (fundSub s))
...| P.TmEqReflSubst a s =
  termSub (TmRefl (tmErase a)) (sbErase s) (reflTerm (tmErase a) (fundTerm a)) (fundSub s)
...| P.TmEqJSubst t s = fundTmSubst t s
...| Γ⊢ℕγ≡ℕ@(P.TmEqNatSubst _) = equalTerm (TmEqSym (tmEqErase Γ⊢ℕγ≡ℕ)) natTerm
...| Γ⊢Zγ≡Z@(P.TmEqZeroSubst _) = equalTerm (TmEqSym (tmEqErase Γ⊢Zγ≡Z)) zeroTerm
...| P.TmEqSuccSubst Δ⊢Sa∷Nat Γ⊢γ⇒Δ =
  convertTerm
    (tyEqNatSubst (sbErase Γ⊢γ⇒Δ))
    (fundTmSubst Δ⊢Sa∷Nat Γ⊢γ⇒Δ)
...| P.TmEqNatElimSubst Δ⊢elim∷Ac Γ⊢γ⇒Δ =
  fundTmSubst Δ⊢elim∷Ac Γ⊢γ⇒Δ
...| P.TmEqLiftTSubst X g = convertTerm (tyEqUSubst (sbErase g))
  (termSub (TmLiftT (tmErase X)) (sbErase g) (liftTerm (tmErase X) (fundTerm X)) (fundSub g))
...| P.TmEqQuoteSubst t g =
  termSub (TmQuote (tmErase t)) (sbErase g) (quotationTerm (tmErase t) (fundTerm t)) (fundSub g)
...| P.TmEqSpliceSubst X a g = let
    v = spliceTerm (tyErase X) (tmErase a) (fundType X) (fundTerm a)
  in termSub (TmSplice (tyErase X) (tmErase a)) (sbErase g) v (fundSub g)
...| P.TmEqThunkTySubst X g = convertTerm (tyEqUSubst (sbErase g))
  (termSub (TmU (tmErase X)) (sbErase g) (uTerm (tmErase X) (fundTerm X)) (fundSub g))
...| P.TmEqThunkSubst t g =
  termSub (TmThunk (tmErase t)) (sbErase g) (thunkTerm (tmErase t) (fundTerm t)) (fundSub g)
...| P.TmEqForceSubst X a g = let
    v = forceTerm (tyErase X) (tmErase a) (fundType X) (fundTerm a)
  in termSub (TmForce (tyErase X) (tmErase a)) (sbErase g) v (fundSub g)
...| P.TmEqFreeSubst A g = convertTerm (tyEqUSubst (sbErase g))
  (termSub (TmFree (tmErase A)) (sbErase g) (freeTerm (tmErase A) (fundTerm A)) (fundSub g))
...| P.TmEqRetSubst a g =
  termSub (TmRet (tmErase a)) (sbErase g) (retTerm (tmErase a) (fundTerm a)) (fundSub g)
...| P.TmEqBindSubst A X t k g = let
    v = bindTerm (tyErase A) (tyErase X) (tmErase t) (tmErase k)
          (fundType A) (fundType X) (fundTerm t) (fundTerm k)
  in termSub (TmBind (tyErase A) (tyErase X) (tmErase t) (tmErase k)) (sbErase g) v (fundSub g)
...| Γ⊢aδγ≡a[δ∘γ]@(P.TmEqSubstSubst Ξ⊢a∷A Δ⊢δ⇒Ξ Γ⊢γ⇒Δ) = let
    Γ⊢δ∘γ⇒Ξ = SbComp (sbErase Δ⊢δ⇒Ξ) (sbErase Γ⊢γ⇒Δ)
    Γ⊨a[δ∘γ] = termSub (tmErase Ξ⊢a∷A) Γ⊢δ∘γ⇒Ξ (fundTerm Ξ⊢a∷A) (fundSbComp Δ⊢δ⇒Ξ Γ⊢γ⇒Δ)
  in equalTerm (TmEqSym (tmEqErase Γ⊢aδγ≡a[δ∘γ])) Γ⊨a[δ∘γ]
...| Γ⊢Uγ≡U@(P.TmEqUSubst {u = u} _) =
  equalTerm (TmEqSym (tmEqErase Γ⊢Uγ≡U)) (universeTerm u)
-- β rules
...| P.TmEqPiBeta Γ⊢A Γ◁A⊢b∷B Γ⊢a∷A = let
    Γ◁A⊨b∷B = fundTerm Γ◁A⊢b∷B
    Γ◁A⊢b∷B′ = tmErase Γ◁A⊢b∷B
    Γ⊨λb∷PiAB = lamTerm (tyErase Γ⊢A) Γ◁A⊢b∷B′ (fundType Γ⊢A) Γ◁A⊨b∷B
  in appTerm (TmLam Γ◁A⊢b∷B′) (tmErase Γ⊢a∷A) (typeOf Γ◁A⊨b∷B) Γ⊨λb∷PiAB (fundTerm Γ⊢a∷A)
...| eq@(P.TmEqFst₁Beta a) = equalTerm (TmEqSym (tmEqErase eq)) (fundTerm a)
...| eq@(P.TmEqSnd₁Beta _) = equalTerm (TmEqSym (tmEqErase eq)) tuple₀Term
...| eq@(P.TmEqFstBeta _ _ a _) = equalTerm (TmEqSym (tmEqErase eq)) (fundTerm a)
...| eq@(P.TmEqSndBeta _ _ _ b) = equalTerm (TmEqSym (tmEqErase eq)) (fundTerm b)
...| P.TmEqSig₁Eta _ p = fundTerm p
...| P.TmEqSigmaEta _ _ p = fundTerm p
...| beta@(P.TmEqIdBeta _ _ _ d) = equalTerm (TmEqSym (tmEqErase beta)) (fundTerm d)
...| Γ⊢elimZ≡a@(P.TmEqNatElimZero _ Γ⊢a∷A[id◀Z] _) =
  equalTerm (TmEqSym (tmEqErase Γ⊢elimZ≡a)) (fundTerm Γ⊢a∷A[id◀Z])
...| P.TmEqNatElimSucc Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] Γ⊢c∷Nat =
  natElimTerm
    (tyErase Γ◁ℕ⊢A) (tmErase Γ⊢a∷A[id◀Z]) (tmErase Γ◁ℕ◁A⊢b∷A[drop2◀SVar1]) (TmSucc (tmErase Γ⊢c∷Nat))
    (fundType Γ◁ℕ⊢A) (fundTerm Γ⊢a∷A[id◀Z]) (fundTerm Γ◁ℕ◁A⊢b∷A[drop2◀SVar1]) (succTerm (tmErase Γ⊢c∷Nat) (fundTerm Γ⊢c∷Nat))
...| eq@(P.TmEqSpliceBeta r) = equalTerm (TmEqSym (tmEqErase eq)) (fundTerm r)
...| eq@(P.TmEqForceBeta t) = equalTerm (TmEqSym (tmEqErase eq)) (fundTerm t)
...| P.TmEqBindBeta A X a k =
  bindTerm (tyErase A) (tyErase X) (TmRet (tmErase a)) (tmErase k)
    (fundType A) (fundType X) (retTerm (tmErase a) (fundTerm a)) (fundTerm k)
...| P.TmEqUEta _ a = fundTerm a
...| P.TmEqPiEta Γ⊢f∷PiAB = fundTerm Γ⊢f∷PiAB

-- fundSbEq : Γ P.⊢ γ ≡ⱼ δ ⇒ Δ → ValidSub Γ γ Δ
fundSbEq sbEq with sbEq
...| P.SbEqSym Γ⊢γ₂≡γ₁⇒Δ = equalSub (sbEqErase Γ⊢γ₂≡γ₁⇒Δ) (fundSbEq Γ⊢γ₂≡γ₁⇒Δ)
...| P.SbEqTrans Γ⊢γ₁≡γ₂⇒Δ _ = fundSbEq Γ⊢γ₁≡γ₂⇒Δ
...| P.SbEqExt Γ⊢γ₁≡γ₂⇒Δ Δ⊢A Γ⊢a≡b∷Aγ₁ =
  subExt
    (leftSb Γ⊢γ₁≡γ₂⇒Δ)
    (tyErase Δ⊢A)
    (leftTm Γ⊢a≡b∷Aγ₁)
    (fundSbEq Γ⊢γ₁≡γ₂⇒Δ)
    (fundEq Γ⊢a≡b∷Aγ₁)
...| P.SbEqComp Δ⊢δ₁≡δ₂⇒Ξ Γ⊢γ₁≡γ₂⇒Δ =
  subComp (leftSb Δ⊢δ₁≡δ₂⇒Ξ) (leftSb Γ⊢γ₁≡γ₂⇒Δ) (fundSbEq Δ⊢δ₁≡δ₂⇒Ξ) (fundSbEq Γ⊢γ₁≡γ₂⇒Δ)
...| P.SbEqConv Γ⊢γ₁≡γ₂⇒Δ₁ ⊢Δ₁≡Δ₂ = λ env → let
    θ , ⟦γ⟧⇝θ , Δ₁~θ = fundSbEq Γ⊢γ₁≡γ₂⇒Δ₁ env
  in θ , ⟦γ⟧⇝θ , envConvert (ctxEqErase ⊢Δ₁≡Δ₂) Δ₁~θ
...| P.SbEqCompAssoc Ξ⊢ξ⇒Θ Δ⊢δ⇒Ξ Γ⊢γ⇒Δ = subComp (SbComp (sbErase Ξ⊢ξ⇒Θ) (sbErase Δ⊢δ⇒Ξ)) (sbErase Γ⊢γ⇒Δ)
  (fundSbComp Ξ⊢ξ⇒Θ Δ⊢δ⇒Ξ) (fundSub Γ⊢γ⇒Δ)
...| P.SbEqIdₗ Δ⊢id⇒Ξ Γ⊢γ⇒Δ =
  fundSbComp Δ⊢id⇒Ξ Γ⊢γ⇒Δ
...| P.SbEqIdᵣ Δ⊢γ⇒Ξ Γ⊢id⇒Δ =
  fundSbComp Δ⊢γ⇒Ξ Γ⊢id⇒Δ
...| Γ⊢drop1◀Var0≡id@(P.SbEqExtVar _) = equalSub (SbEqSym (sbEqErase Γ⊢drop1◀Var0≡id)) subId
...| P.SbEqDropExt Δ⊢drop1⇒Ξ Γ⊢γ◀a⇒Δ =
  fundSbComp Δ⊢drop1⇒Ξ Γ⊢γ◀a⇒Δ
...| P.SbEqDropComp Δ⊢dropX⇒Ξ Γ⊢drop1⇒Δ =
  fundSbComp Δ⊢dropX⇒Ξ Γ⊢drop1⇒Δ
...| P.SbEqExtComp Δ⊢δ◀a⇒Ξ Γ⊢γ⇒Δ =
  fundSbComp Δ⊢δ◀a⇒Ξ Γ⊢γ⇒Δ
