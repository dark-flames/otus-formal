{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Rules.Bridge where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Soundness.Weakening
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Stability
open import Otus.TwoLevel.Semantics.Soundness.Environment
open import Otus.TwoLevel.Semantics.Soundness.Rules.Universe

open Related
open Product
open GluedTy
open GluedTm
open Realizer
open PropositionalEq
open Layer using (PERUnivLift)
open Unit

private
  variable
    Γ Δ : Context
    A a f : Tm _
    T v : Dom _
    u : Universe
    X : Obj

private
  codeType : ∀ {u} (dom : T ~ T ∈ ⟦Univ⟧ u) → Γ ⊢ A → RealTy dom Γ A →
    RealTy (PERUnivLift dom) Γ (LiftT A)
  codeType dom A d = glueTy (tyLiftT A)
    (λ r → let N , rb , tyEqJdg _ eq = quoteType d r
            in LiftT N , RbLift rb , tyEqTrans (tyEqLiftTSubst A (wkSub r)) (tyEqRussel (TmEqLiftT eq)))
    (λ r → _ , tyEqLiftTSubst A (wkSub r) , typeWeak dom d r)

  codeUniverse : Γ ⊢ A ∈ᵤ u → NormalAt Γ A (Univ u) (↓ T ∷ VUniv u) →
    NormalAt Γ (LiftT A) (Univ u) (↓ VLift T ∷ VUniv u)
  codeUniverse A norm r with norm r
  ... | N , RbTy rb , eq = let
      conv = tyEqUSubst (wkSub r)
      step = TmEqTrans (TmEqLiftTSubst A (wkSub r)) (TmEqLiftT (TmEqConv eq (tyEqUSubst (wkSub r))))
    in LiftT N , RbTy (RbLift rb) , tmEqConv' step conv

liftTerm : Γ ⊢ A ∈ᵤ u → ValidTerm Γ A (Univ u) → ValidTerm Γ (LiftT A) (Univ u)
liftTerm A va env with va env
... | instanceTm ETmUniv run (realizes p _ d) = let
    s = envTyped env
    dom , D = universeData p d
    code = PERUnivLift dom
    eq = TmEqLiftTSubst A s
    ty = typeChange code (tyEqSym (tyEqRussel eq)) (codeType dom (formed D) D)
    norm = codeUniverse (TmTyConv (typed d) (tyEqUSubst s)) (normalEq (tmEqRefl (typed d)) (tyEqUSubst s) (termReadback d))
  in instanceTm ETmUniv (ETmLift run)
       (inUniverse code ty (TmSubst (TmLiftT A) s) (tyEqUSubst s) (normalEq (TmEqSym eq) (tyEqSym (tyEqUSubst s)) norm))

private
  -- Observe a quotation by splicing it at each weakening. Its normal
  -- form comes from the original object, including its type-directed η.
  codeIntro : ∀ {u} (dom : T ~ T ∈ ⟦Univ⟧ u) → RealTm dom Γ a A v →
    RealTm (PERUnivLift dom) Γ (Quote a) (LiftT A) (VQuote v)
  codeIntro {T} {Γ} {a} {A} {v} dom d = let
      ty = typed d
      D = formed (gluedType d)
      quoted = TmQuote ty
      act : Observations.termShape (gluing (PERUnivLift dom)) Γ (Quote a) (LiftT A) (VQuote v)
      act = λ r eq → let
          g = wkSub r
          view = tyEqLiftTSubst D g
          step = TmEqConv (TmEqTrans (TmEqSym eq) (TmEqQuoteSubst ty g)) view
          beta = TmEqTrans (TmEqSplice (tySubst D g) step) (TmEqSpliceBeta (TmSubst ty g))
          body = termChange dom (TmEqSym beta) (tyEqRefl (tySubst D g)) (termWeak dom d r)
        in _ , _ , view , ESplice , body
    in glueTm quoted (codeType dom D (gluedType d)) (λ r → let
        g = wkSub r
        b , rb , eq = termReadback d r
        step = TmEqTrans (TmEqQuoteSubst ty g) (tmEqConv' (TmEqQuote eq) (tyEqLiftTSubst D g))
      in Quote b , RbQuote rb , step) act

quotationTerm : Γ ⊢ a ∷ A → ValidTerm Γ a A → ValidTerm Γ (Quote a) (LiftT A)
quotationTerm a va env with va env
... | instanceTm T x (realizes dom h d) = let
    s = envTyped env
    v = realizes (PERUnivLift dom) (PERQuote h) (codeIntro dom d)
    eq = tyEqLiftTSubst (tmWfTy a) s
    change = TmEqSym (TmEqConv (TmEqQuoteSubst a s) eq)
  in instanceTm (ETmLift T) (ETmQuote x) (changeReal change (tyEqSym eq) v)

private
  representative : ∀ {s} {a A : Tm s} → Γ ⊢ a ∷ A → Γ ⊢ a [ idₛ ]ₑ ≡ⱼ a ∷ A [ idₛ ]ₑ
  representative a = tmEqConv' (TmEqSubstId a) (tyEqSubstId (tmWfTy a))

  -- The view obtained from the scrutinee and the type supplied by the
  -- rule may differ syntactically. Their readbacks at T agree.
  realizeSplice : ∀ {u W′} {a A b B : Obj} {d : T ~ W′ ∈ ⟦Univ⟧ u} → RealTm d Γ a A v → RealTy d Γ B →
    v ~ v ∈ ⟦El⟧ d → Γ ⊢ b ≡ⱼ a ∷ B → Realizer Γ b B v T
  realizeSplice {d = d} a B h eq = let
      A = gluedType a
      conv = sameType (formed A) (formed B) (quoteType A) (quoteType B)
    in realizesAt d h (termChange d (tmEqConv' (TmEqSym eq) conv) conv a)

  spliceRelated : ∀ {R a b} → PERLift R a b → Related (Spliced a) (Spliced b) R
  spliceRelated (PERQuote h) = related ESplice ESplice h
  spliceRelated (PERLiftNe _ h) = related ESpliceN ESpliceN h

spliceTerm : Γ ⊢ X → Γ ⊢ f ∷ LiftT X → ValidType Γ X → ValidTerm Γ f (LiftT X) →
  ValidTerm Γ (Splice f) X
spliceTerm A f va vf env with vf env
... | instanceTm (ETmLift T) run (realizes (PERUnivLift dom) member p) = let
    related l _ h = spliceRelated member
    s = envTyped env
    _ , _ , _ , spliced , d = termData p (wkId (sbWfCtx s)) (representative (typed p))
    mem = ~-left (⟦El⟧ dom) (~-convₗ (⟦El⟧ dom) (spliceCong refl spliced l) h)
    value = realizeSplice {d = dom} d (instanceTypeAt (va env) T dom) mem (TmEqSpliceSubst A f s)
  in instanceTm T (ETmSplice run spliced) value
