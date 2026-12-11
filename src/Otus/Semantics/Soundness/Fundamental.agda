{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Fundamental where

open import Otus.Utils
open import Otus.Syntax
import Otus.Syntax.Typed.Presupposition.Base as P
open import Otus.Syntax.Typed.Presupposition.Erase
open import Otus.Semantics.Soundness.Environment
open import Otus.Semantics.Soundness.Conversion
open import Otus.Semantics.Soundness.Rules.Subst
open import Otus.Semantics.Soundness.Rules.Universe
open import Otus.Semantics.Soundness.Rules.Pi
open import Otus.Semantics.Soundness.Rules.Nat

open Product

private
  variable
    Γ Δ : Context
    A B a b c X : Term
    γ δ : Substitution

  leftTm : Γ P.⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ∷ A
  leftTm p = proj₁ (tmEqWf (tmEqErase p))

  leftSb : Γ P.⊢ γ ≡ⱼ δ ⇒ Δ → Γ ⊢ γ ⇒ Δ
  leftSb p = proj₁ (sbEqWf (sbEqErase p))

  Parts : Context → Type → Type → Set
  Parts Γ A B = ValidType Γ A × ValidType (Γ ◁ A) B

fundCtx : P.⊢ Γ → ValidCtx Γ
fundType : Γ P.⊢ A → ValidType Γ A
fundTerm : Γ P.⊢ a ∷ A → ValidTerm Γ a A
fundSub : Γ P.⊢ γ ⇒ Δ → ValidSub Γ γ Δ

private
  -- Conversion can give a function its Pi type. Recover the domain and
  -- codomain interpretations from the actual formation or equality premises.
  assignedPi : Γ P.⊢ a ∷ Pi A B → Parts Γ A B
  formedPi : Γ P.⊢ Pi A B ∷ X → Parts Γ A B
  leftPi : Γ P.⊢ Pi A B ≡ⱼ a ∷ X → Parts Γ A B
  rightPi : Γ P.⊢ a ≡ⱼ Pi A B ∷ X → Parts Γ A B
  extPi : Γ P.⊢ γ ◀ Pi A B ⇒ Δ → Parts Γ A B
  fundEq : Γ P.⊢ a ≡ⱼ b ∷ A → ValidTerm Γ a A
  fundSbEq : Γ P.⊢ γ ≡ⱼ δ ⇒ Δ → ValidSub Γ γ Δ

fundCtx P.CEmp = empty
fundCtx (P.CExt p q) = extend (fundCtx p) (tyErase q) (fundType q)
fundType (P.tyJdg u p) = decode (fundTerm p)

fundTerm (P.TmVarᶻ p) = varZero (tyErase p)
fundTerm (P.TmVarˢ p q) = varSuc (tmErase p) (tyErase q) (fundTerm p)
fundTerm (P.TmPi p q) = piTerm (tmErase p) (tmErase q) (fundTerm p) (fundTerm q)
fundTerm (P.TmLam p q) = lamTerm (tyErase p) (tmErase q) (fundType p) (fundTerm q)
fundTerm (P.TmApp p q) = appTerm (tmErase p) (tmErase q) (proj₂ (assignedPi p)) (fundTerm p) (fundTerm q)
fundTerm (P.TmNat _) = natTerm
fundTerm (P.TmZero _) = zeroTerm
fundTerm (P.TmSucc p) = succTerm (tmErase p) (fundTerm p)
fundTerm (P.TmNatElim p z s n) = natElimTerm (tyErase p) (tmErase z) (tmErase s) (tmErase n)
  (fundType p) (fundTerm z) (fundTerm s) (fundTerm n)
fundTerm (P.TmSubst p g) = termSub (tmErase p) (sbErase g) (fundTerm p) (fundSub g)
fundTerm (P.TmUniv {u = u} _) = universeTerm u
fundTerm (P.TmCum p) = cumTerm (fundTerm p)
fundTerm (P.TmTyConv p eq) = convertTerm (tyEqErase eq) (fundTerm p)

fundSub (P.SbId _) = subId
fundSub (P.SbDropˢ g A) = subDrop (sbErase g) (tyErase A) (fundSub g)
fundSub (P.SbExt g A a) = subExt (sbErase g) (tyErase A) (tmErase a) (fundSub g) (fundTerm a)
fundSub (P.SbComp d g) = subComp (sbErase d) (sbErase g) (fundSub d) (fundSub g)
fundSub (P.SbConv g eq) env = let θ , run , r = fundSub g env in θ , run , envConvert (ctxEqErase eq) r

assignedPi (P.TmLam A b) = fundType A , typeOf (fundTerm b)
assignedPi (P.TmTyConv p (P.tyEqJdg _ q)) = rightPi q

formedPi (P.TmPi A B) = decode (fundTerm A) , decode (fundTerm B)
formedPi (P.TmCum p) = formedPi p
formedPi (P.TmTyConv p _) = formedPi p

extPi (P.SbExt g A a) = formedPi a
extPi (P.SbConv g _) = extPi g

leftPi (P.TmEqSym p) = rightPi p
leftPi (P.TmEqTrans p _) = leftPi p
leftPi (P.TmEqPi _ A B) = decode (fundEq A) , decode (fundEq B)
leftPi (P.TmEqCum p) = leftPi p
leftPi (P.TmEqConv p _) = leftPi p
leftPi (P.TmEqPiEta f) = formedPi f

rightPi (P.TmEqSym p) = leftPi p
rightPi (P.TmEqTrans _ q) = rightPi q
rightPi (P.TmEqPi _ a b) = let
    eq = tyEqRussel (tmEqErase a)
    A , A′ = tyEqWf eq
    ctx = ctxEqExt₂ (tyWfCtx A) A A′ eq
  in decode (equalTerm (tmEqErase a) (fundEq a)) , contextType ctx (decode (equalTerm (tmEqErase b) (fundEq b)))
rightPi (P.TmEqCum p) = rightPi p
rightPi (P.TmEqConv p _) = rightPi p
rightPi (P.TmEqSubstId p) = formedPi p
rightPi (P.TmEqSubstVarExt _ g) = extPi g
rightPi (P.TmEqPiSubst p g) = let
    A , B = piTyInversion (tyRussel (tmErase p))
    va , vb = formedPi p
    s = sbErase g
    vs = fundSub g
  in typeSub A s va vs , typeSub B (liftSb s A) vb (subLift s A vs va)
rightPi (P.TmEqNatElimZero _ z _) = formedPi z
rightPi (P.TmEqNatEta p) = formedPi p

fundEq (P.TmEqSym p) = equalTerm (tmEqErase p) (fundEq p)
fundEq (P.TmEqTrans p _) = fundEq p
fundEq (P.TmEqLam A p) = lamTerm (tyErase A) (leftTm p) (fundType A) (fundEq p)
fundEq (P.TmEqPi _ p q) = piTerm (leftTm p) (leftTm q) (fundEq p) (fundEq q)
fundEq (P.TmEqApp (P.tyJdg _ ty) p q) = appTerm (leftTm p) (leftTm q) (proj₂ (formedPi ty)) (fundEq p) (fundEq q)
fundEq (P.TmEqSucc p) = succTerm (leftTm p) (fundEq p)
fundEq (P.TmEqNatElim A _ z s n) = natElimTerm (tyErase A) (leftTm z) (leftTm s) (leftTm n)
  (fundType A) (fundEq z) (fundEq s) (fundEq n)
fundEq (P.TmEqSubst p g) = termSub (leftTm p) (leftSb g) (fundEq p) (fundSbEq g)
fundEq (P.TmEqCum p) = cumTerm (fundEq p)
fundEq (P.TmEqConv p eq) = convertTerm (tyEqErase eq) (fundEq p)
fundEq eq@(P.TmEqSubstId p) = equalTerm (TmEqSym (tmEqErase eq)) (fundTerm p)
fundEq (P.TmEqSubstVarExt p g) = termSub (tmErase p) (sbErase g) (fundTerm p) (fundSub g)
fundEq (P.TmEqSubstVarDrop p g) = termSub (tmErase p) (sbErase g) (fundTerm p) (fundSub g)
fundEq (P.TmEqLamSubst p g) = termSub (tmErase p) (sbErase g) (fundTerm p) (fundSub g)
fundEq (P.TmEqPiSubst p g) = convertTerm (tyEqUSubst (sbErase g)) (termSub (tmErase p) (sbErase g) (fundTerm p) (fundSub g))
fundEq (P.TmEqAppSubst p g) = termSub (tmErase p) (sbErase g) (fundTerm p) (fundSub g)
fundEq eq@(P.TmEqNatSubst _) = equalTerm (TmEqSym (tmEqErase eq)) natTerm
fundEq eq@(P.TmEqZeroSubst _) = equalTerm (TmEqSym (tmEqErase eq)) zeroTerm
fundEq (P.TmEqSuccSubst p g) = convertTerm (tyEqNatSubst (sbErase g)) (termSub (tmErase p) (sbErase g) (fundTerm p) (fundSub g))
fundEq (P.TmEqNatElimSubst p g) = termSub (tmErase p) (sbErase g) (fundTerm p) (fundSub g)
fundEq eq@(P.TmEqSubstSubst p d g) = let
    ds = sbErase d
    gs = sbErase g
  in equalTerm (TmEqSym (tmEqErase eq))
       (termSub (tmErase p) (SbComp ds gs) (fundTerm p) (subComp ds gs (fundSub d) (fundSub g)))
fundEq eq@(P.TmEqUSubst {u = u} _) = equalTerm (TmEqSym (tmEqErase eq)) (universeTerm u)
fundEq (P.TmEqPiBeta A b a) = let
    vb = fundTerm b
    body = tmErase b
  in appTerm (TmLam body) (tmErase a) (typeOf vb) (lamTerm (tyErase A) body (fundType A) vb) (fundTerm a)
fundEq eq@(P.TmEqNatElimZero _ z _) = equalTerm (TmEqSym (tmEqErase eq)) (fundTerm z)
fundEq (P.TmEqNatElimSucc A z s n) = natElimTerm (tyErase A) (tmErase z) (tmErase s) (TmSucc (tmErase n))
  (fundType A) (fundTerm z) (fundTerm s) (succTerm (tmErase n) (fundTerm n))
fundEq (P.TmEqPiEta p) = fundTerm p
fundEq eq@(P.TmEqNatEta p) = equalTerm (TmEqSym (tmEqErase eq)) (fundTerm p)

fundSbEq (P.SbEqSym p) = equalSub (sbEqErase p) (fundSbEq p)
fundSbEq (P.SbEqTrans p _) = fundSbEq p
fundSbEq (P.SbEqExt g A p) = subExt (leftSb g) (tyErase A) (leftTm p) (fundSbEq g) (fundEq p)
fundSbEq (P.SbEqComp d g) = subComp (leftSb d) (leftSb g) (fundSbEq d) (fundSbEq g)
fundSbEq (P.SbEqConv g eq) env = let θ , run , r = fundSbEq g env in θ , run , envConvert (ctxEqErase eq) r
fundSbEq (P.SbEqCompAssoc x d g) = subComp (SbComp (sbErase x) (sbErase d)) (sbErase g)
  (subComp (sbErase x) (sbErase d) (fundSub x) (fundSub d)) (fundSub g)
fundSbEq (P.SbEqIdₗ d g) = subComp (sbErase d) (sbErase g) (fundSub d) (fundSub g)
fundSbEq (P.SbEqIdᵣ d g) = subComp (sbErase d) (sbErase g) (fundSub d) (fundSub g)
fundSbEq eq@(P.SbEqExtVar _) = equalSub (SbEqSym (sbEqErase eq)) subId
fundSbEq (P.SbEqDropExt d g) = subComp (sbErase d) (sbErase g) (fundSub d) (fundSub g)
fundSbEq (P.SbEqDropComp d g) = subComp (sbErase d) (sbErase g) (fundSub d) (fundSub g)
fundSbEq (P.SbEqExtComp d g) = subComp (sbErase d) (sbErase g) (fundSub d) (fundSub g)
