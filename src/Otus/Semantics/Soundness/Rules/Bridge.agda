{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness.Rules.Bridge where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Univ
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Interpretation
open import Otus.Semantics.Completeness.Rules.Bridge using (spliceNe)
open import Otus.Semantics.Soundness.Reflection
open import Otus.Semantics.Soundness.Weakening
open import Otus.Semantics.Soundness.Relation
open import Otus.Semantics.Soundness.Stability
open import Otus.Semantics.Soundness.Environment
open import Otus.Semantics.Soundness.Rules.Universe

open Product
open GluedTy
open GluedTm
open Layer using (PERUnivLift; PERF)
open Unit

private
  variable
    Γ : Context
    A a : Obj
    f : Comp
    T v : Object
    u : Universe
    X : Obj

private
  codeType : ∀ {u} (dom : T ~ T ∈ ⟦Univ⟧ u) → Γ ⊢ A → RealTy dom Γ A →
    RealTy (PERUnivLift dom) Γ (LiftT A)
  codeType dom A d = glueTy (tyLiftT A)
    (λ r → let N , rb , tyEqJdg _ eq = quoteType d r
            in LiftT N , RbLift rb , tyEqTrans (tyEqLiftTSubst A (wkSub r)) (tyEqRussel (TmEqLiftT eq)))
    tt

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
  codeIntro : ∀ {u} (dom : T ~ T ∈ ⟦Univ⟧ u) → RealTm dom Γ a A v →
    RealTm (PERUnivLift dom) Γ (Quote a) (LiftT A) (VQuote v)
  codeIntro {T} {Γ} {a} {A} {v} dom d = let
      ty = typed d
      D = formed (gluedType d)
      norm : NormalAt Γ (Quote a) (LiftT A) (↓ VQuote v ∷ VLift T)
      norm = λ r → let
          g = wkSub r
          b , rb , eq = termReadback d r
          step = TmEqTrans (TmEqQuoteSubst ty g) (tmEqConv' (TmEqQuote eq) (tyEqLiftTSubst D g))
        in Quote b , RbQuote rb , step
    in glueTm (TmQuote ty) (codeType dom D (gluedType d)) norm λ r eq →
      quotedBody (TmEqConv (TmEqTrans (TmEqSym eq) (TmEqQuoteSubst ty (wkSub r)))
                           (tyEqLiftTSubst D (wkSub r))) (termWeak dom d r)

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

-- The two stuck cases share the same readback proof. For a returned
-- quotation, first expose the return, then the quoted object itself.
private module Splicing {u Γ T A f} (dom : T ~ T ∈ ⟦Univ⟧ u) (d : RealTy dom Γ A) where
  P = PERF {k = 0} (PERUnivLift dom)
  D = formed d

  neutral : ∀ {v} {head : SpliceHead v} → RealTm P Γ f (Free 0 (LiftT A)) v →
    NeutralAt Γ (Splice A f) A (NSplice T head)
  neutral a r = let
      g = wkSub r
      B , rb , eq = quoteType d r
      b , read , h = termReadback a r
      step = TmEqSplice eq (TmEqConv h (tyEqSpliceInputSubst D g))
    in Splice B b , RbNSplice rb read , TmEqTrans (TmEqSpliceSubst D (typed a) g) step

  stuck : ∀ {v} {head : SpliceHead v} → v ~ v ∈ ⟦El⟧ P → RealTm P Γ f (Free 0 (LiftT A)) v →
    Realizer Γ (Splice A f) A (↑ NSplice T head ∷ T) T
  stuck h a = let
      ne = spliceNe dom h
      typedSplice = TmSplice D (typed a)
    in realizes dom (Readback.reflectNe u dom ne) (reflect dom ne typedSplice d (neutral a))

  run : ∀ {v} → v ~ v ∈ ⟦El⟧ P → RealTm P Γ f (Free 0 (LiftT A)) v →
    Σ[ x ∈ Object ] Spliced T v x × Realizer Γ (Splice A f) A x T
  run h@(blocked _) a = _ , ESpliceN , stuck h a
  run h@(returns (PERLiftNe _)) a = _ , ESpliceRetN , stuck h a
  run (returns (PERQuote h)) a with termData a (wkId (tyWfCtx D)) (representative (typed a))
  ... | yielded ret b with termData b (wkId (tyWfCtx D)) (representative (typed b))
  ... | quotedBody q body = let
      -- The payload and body may have changed type by conversion.
      -- Compare each with the declared target at their shared readback.
      code = gluedType b
      target = codeType dom D d
      outer = sameType (formed code) (formed target) (quoteType code) (quoteType target)
      inner = gluedType body
      conv = sameType (formed inner) D (quoteType inner) (quoteType d)
      producer = TmEqTrans (TmEqConv ret (tyEqFree outer)) (TmEqRet (TmEqConv q (tyEqLiftT conv)))
      beta = TmEqTrans (TmEqSplice (tyEqRefl D) producer) (TmEqSpliceBeta (TmTyConv (typed body) conv))
    in _ , ESplice , realizes dom h (termChange dom (tmEqConv' (TmEqSym beta) conv) conv body)

spliceTerm : Γ ⊢ X → Γ ⊢ f ∷ Free 0 (LiftT X) → ValidType Γ X → ValidTerm Γ f (Free 0 (LiftT X)) →
  ValidTerm Γ (Splice X f) X
spliceTerm A f va vf env with vf env
... | instanceTm (ETmFree (ETmLift T)) run (realizes (PERF (PERUnivLift dom)) h p) = let
    s = envTyped env
    d = instanceTypeAt (va env) T dom
    module S = Splicing dom d
    prod = termChange S.P (tmEqRefl (typed p)) (tyEqSpliceInputSubst A s) p
    _ , eval , value = S.run h prod
    prop = TmEqSpliceSubst A f s
  in instanceTm T (ETmSplice T run eval) (changeReal (TmEqSym prop) (tyEqRefl (formed d)) value)
