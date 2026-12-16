{-# OPTIONS --without-K  --safe #-}
module Otus.Syntax.Typed.Properties.Core where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Syntax.Typed.Base
open import Otus.Syntax.Typed.Properties.Sigma
open import Otus.Syntax.Typed.Properties.Reason
open import Otus.Syntax.Typed.Properties.Utils
open import Otus.Syntax.Typed.Properties.Presupposition
open import Otus.Syntax.Typed.Properties.Context
open import Otus.Syntax.Typed.Properties.Heter.Base
open import Otus.Syntax.Typed.Properties.Heter.Rules
open import Otus.Syntax.Typed.Properties.Inversion
open import Otus.Syntax.Typed.Properties.Subst

open import Otus.Syntax.Typed.Cumulativity

open Product

open import Otus.Syntax.Typed.Properties.Identity

private
  variable
    π : Arrow _ _
    Γ Δ : Context
    γ γ₁ γ₂ : Substitution
    f a b A B T : Tm _

private
  substConversion : Γ ⊢ γ ⇒ Δ → Conversion (_⊢_≡ⱼ_ Δ) A B
    → Conversion (_⊢_≡ⱼ_ Γ) (A [ γ ]ₑ) (B [ γ ]ₑ)
  substConversion sb = mapConversion (λ X → X [ _ ]ₑ) (λ eq → equal (tyEqSubst₁ eq sb))
    (λ u → equal (tyEqUSubst sb) then raise then equal (tyEqSym (tyEqUSubst sb)))

  convertTm : Conversion (_⊢_≡ⱼ_ Γ) A B → Γ ⊢ a ∷ A → Γ ⊢ a ∷ B
  convertTm = convert TmTyConv TmCum

  piSubstTyping : Δ ⊢ Pi π A B ∷ T → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Pi π (A [ γ ]ₑ) (B [ liftAt A γ ]ₑ) ∷ T [ γ ]ₑ
  piSubstTyping (TmPi Δ⊢A∈u₁ Δ◁A⊢B∈u₂) Γ⊢γ⇒Δ = let
      Γ◁Aγ⊢liftγ⇒Δ◁A = liftSb Γ⊢γ⇒Δ (tyRussel Δ⊢A∈u₁)
      Γ⊢Aγ∈u₁ = TmTyConv (TmSubst Δ⊢A∈u₁ Γ⊢γ⇒Δ) (tyEqUSubst Γ⊢γ⇒Δ)
      Γ◁Aγ⊢B[liftγ]∈u₂ = TmTyConv (TmSubst Δ◁A⊢B∈u₂ Γ◁Aγ⊢liftγ⇒Δ◁A) (tyEqUSubst Γ◁Aγ⊢liftγ⇒Δ◁A)
    in tmTyConv' (TmPi Γ⊢Aγ∈u₁ Γ◁Aγ⊢B[liftγ]∈u₂) (tyEqUSubst Γ⊢γ⇒Δ)
  piSubstTyping (TmCum Δ⊢PiAB∈u) Γ⊢γ⇒Δ = let
      Γ⊢Pi∈u = TmTyConv (piSubstTyping Δ⊢PiAB∈u Γ⊢γ⇒Δ) (tyEqUSubst Γ⊢γ⇒Δ)
    in tmTyConv' (TmCum Γ⊢Pi∈u) (tyEqUSubst Γ⊢γ⇒Δ)
  piSubstTyping (TmTyConv Δ⊢PiAB∷T Δ⊢T≡U) Γ⊢γ⇒Δ =
    TmTyConv (piSubstTyping Δ⊢PiAB∷T Γ⊢γ⇒Δ) (tyEqSubst₁ Δ⊢T≡U Γ⊢γ⇒Δ)

tyLiftT : ∀ {X} → Γ ⊢ X → Γ ⊢ LiftT X
tyLiftT (tyJdg u x) = tyJdg u (TmLiftT x)

tyU : ∀ {X} → Γ ⊢ X → Γ ⊢ U X
tyU (tyJdg u x) = tyJdg u (TmU x)

tyFree : ∀ {n A} → Γ ⊢ A → Γ ⊢ Free n A
tyFree (tyJdg u a) = tyJdg u (TmFree a)

tyEqFree : ∀ {n A B} → Γ ⊢ A ≡ⱼ B → Γ ⊢ Free n A ≡ⱼ Free n B
tyEqFree (tyEqJdg u e) = tyEqJdg u (TmEqFree e)

tyCont : ∀ {A X} → Γ ⊢ A → Γ ⊢ X → Γ ⊢ Cont A X
tyCont a x = tyPi a (tyU (tySubst x (display a)))

tyEqSuspend : ∀ {X Y} → Γ ⊢ X ≡ⱼ Y → Γ ⊢ U X ≡ⱼ U Y
tyEqSuspend (tyEqJdg u e) = tyEqJdg u (TmEqU e)

tyEqLiftT : ∀ {A B} → Γ ⊢ A ≡ⱼ B → Γ ⊢ LiftT A ≡ⱼ LiftT B
tyEqLiftT (tyEqJdg u e) = tyEqJdg u (TmEqLiftT e)

tyEqLiftTSubst : ∀ {X} → Δ ⊢ X → Γ ⊢ γ ⇒ Δ → Γ ⊢ LiftT X [ γ ]ₑ ≡ⱼ LiftT (X [ γ ]ₑ)
tyEqLiftTSubst (tyJdg u x) g = tyEqJdg u (TmEqLiftTSubst x g)

tyEqUSuspend : ∀ {X} → Δ ⊢ X → Γ ⊢ γ ⇒ Δ → Γ ⊢ U X [ γ ]ₑ ≡ⱼ U (X [ γ ]ₑ)
tyEqUSuspend (tyJdg u x) g = tyEqJdg u (TmEqThunkTySubst x g)

tyEqFreeSubst : ∀ {n A} → Δ ⊢ A → Γ ⊢ γ ⇒ Δ → Γ ⊢ Free n A [ γ ]ₑ ≡ⱼ Free n (A [ γ ]ₑ)
tyEqFreeSubst (tyJdg u a) g = tyEqJdg u (TmEqFreeSubst a g)

tyEqSpliceInputSubst : ∀ {A} → Δ ⊢ A → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Free 0 (LiftT A) [ γ ]ₑ ≡ⱼ Free 0 (LiftT (A [ γ ]ₑ))
tyEqSpliceInputSubst A g = tyEqTrans (tyEqFreeSubst (tyLiftT A) g) (tyEqFree (tyEqLiftTSubst A g))

-- Substitution under the continuation crosses a nondependent binder.
tyEqContSubst : ∀ {A X} → Δ ⊢ A → Δ ⊢ X → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Cont A X [ γ ]ₑ ≡ⱼ Cont (A [ γ ]ₑ) (X [ γ ]ₑ)
tyEqContSubst A X g = let
    d = display A
    d′ = display (tySubst A g)
    l = liftSb g A
    c = tyEqTrans (tyEqSubstSubst X d l)
           (tyEqTrans (tyEqSubst₂ X (SbComp d l) (liftDropComm g A)) (tyEqSym (tyEqSubstSubst X g d′)))
    suspension = tyEqTrans (tyEqUSuspend (tySubst X d) l) (tyEqSuspend c)
  in tyEqTrans (tyEqPiSubst (tyCont A X) g) (tyEqPi₂ (tySubst A g) suspension)

forgetArg : ∀ {A : Val} {X : Comp} {a} → Γ ⊢ A → Γ ⊢ X → Γ ⊢ a ∷ A →
  Γ ⊢ X [ drop 1 ]ₑ [ idₛ ◀ a ]ₑ ≡ⱼ X
forgetArg A X a = let
    d = display A
    s = section A a
    c = tyEqSubst₂ X (SbComp d s) (SbEqDropExt d s)
  in tyEqTrans (tyEqSubstSubst X d s) (tyEqTrans c (tyEqSubstId X))

forgetSuspendedArg : ∀ {A : Val} {X : Comp} {a} → Γ ⊢ A → Γ ⊢ X → Γ ⊢ a ∷ A →
  Γ ⊢ U (X [ drop 1 ]ₑ) [ idₛ ◀ a ]ₑ ≡ⱼ U X
forgetSuspendedArg A X a =
  tyEqTrans (tyEqUSuspend (tySubst X (display A)) (section A a)) (tyEqSuspend (forgetArg A X a))

tmWfTy : Γ ⊢ a ∷ A → Γ ⊢ A
tmEqWfTy : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ A

tyEqWf : Γ ⊢ A ≡ⱼ B → Γ ⊢ A × Γ ⊢ B
tmEqWf : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ∷ A × Γ ⊢ b ∷ A
sbEqWf : Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Γ ⊢ γ₁ ⇒ Δ × Γ ⊢ γ₂ ⇒ Δ

private
  pattern lamInv A B Γ⊢A Γ◁A⊢B PiAB⇒T Γ◁A⊢a∷B = A , B , Γ⊢A , Γ◁A⊢B , PiAB⇒T , Γ◁A⊢a∷B
  pattern appInv A B Γ⊢PiAB Γ⊢f∷PiAB Γ⊢a∷A Ba⇒T = A , B , Γ⊢PiAB , Γ⊢f∷PiAB , Γ⊢a∷A , Ba⇒T

lamTmInversion : Γ ⊢ Lam π a ∷ T
  → Σ[ A ∈ Src π ] Σ[ B ∈ Dst π ]
    (Γ ⊢ A) ×
    (Γ ◁ A ⊢ B) ×
    Conversion (_⊢_≡ⱼ_ Γ) (Pi π A B) T ×
    (Γ ◁ A ⊢ a ∷ B)
lamTmInversion tm with tm
...| TmLam Γ◁A⊢a∷B = let
    _ , Γ⊢A = ctxExtInversion (tmWfCtx Γ◁A⊢a∷B)
  in lamInv _ _ Γ⊢A (tmWfTy Γ◁A⊢a∷B) same Γ◁A⊢a∷B
...| TmCum Γ⊢λa∈u = let
    lamInv A B Γ⊢A Γ◁A⊢B PiAB⇒U Γ◁A⊢a∷B = lamTmInversion Γ⊢λa∈u
  in lamInv A B Γ⊢A Γ◁A⊢B (PiAB⇒U then raise) Γ◁A⊢a∷B
...| TmTyConv Γ⊢λa∷G Γ⊢G≡T = let
    lamInv A B Γ⊢A Γ◁A⊢B PiAB⇒G Γ◁A⊢a∷B = lamTmInversion Γ⊢λa∷G
  in lamInv A B Γ⊢A Γ◁A⊢B (PiAB⇒G then equal Γ⊢G≡T) Γ◁A⊢a∷B

appTmInversion : Γ ⊢ f ∙[ π ] a ∷ T
  → Σ[ A ∈ Src π ] Σ[ B ∈ Dst π ]
    (Γ ⊢ Pi π A B) ×
    (Γ ⊢ f ∷ Pi π A B) ×
    (Γ ⊢ a ∷ A) ×
    Conversion (_⊢_≡ⱼ_ Γ) (B [ idₛ ◀ a ]ₑ) T
appTmInversion tm with tm
...| TmApp Γ⊢f∷PiAB Γ⊢a∷A = appInv _ _ (tmWfTy Γ⊢f∷PiAB) Γ⊢f∷PiAB Γ⊢a∷A same
...| TmCum Γ⊢f∙a∈u = let
    appInv A B Γ⊢PiAB Γ⊢f∷PiAB Γ⊢a∷A Ba⇒U = appTmInversion Γ⊢f∙a∈u
  in appInv A B Γ⊢PiAB Γ⊢f∷PiAB Γ⊢a∷A (Ba⇒U then raise)
...| TmTyConv Γ⊢f∙a∷G Γ⊢G≡T = let
    appInv A B Γ⊢PiAB Γ⊢f∷PiAB Γ⊢a∷A Ba⇒G = appTmInversion Γ⊢f∙a∷G
  in appInv A B Γ⊢PiAB Γ⊢f∷PiAB Γ⊢a∷A (Ba⇒G then equal Γ⊢G≡T)

-- tmWfTy : Γ ⊢ a ∷ A → Γ ⊢ A
tmWfTy tm with tm
...| TmVarᶻ Γ⊢A = let
    Γ◁A⊢drop1⇒Γ = display Γ⊢A
  in tySubst Γ⊢A Γ◁A⊢drop1⇒Γ
...| TmVarˢ Γ⊢VarX∷A Γ⊢B = let
    Γ⊢A = tmWfTy Γ⊢VarX∷A
    Γ◁B⊢drop1⇒Γ = display Γ⊢B
  in tySubst Γ⊢A Γ◁B⊢drop1⇒Γ
...| TmPi Γ⊢A∷U Γ◁A⊢B∷U = tyUniv (tmWfCtx Γ⊢A∷U)
...| TmLam Γ◁A⊢b∷B = tyPi (proj₂ (ctxExtInversion (tmWfCtx Γ◁A⊢b∷B))) (tmWfTy Γ◁A⊢b∷B)
...| TmApp Γ⊢f∷PiAB Γ⊢a∷A = let
    Γ⊢PiAB = tmWfTy Γ⊢f∷PiAB
    Γ⊢A , Γ◁A⊢B = piTyInversion Γ⊢PiAB
    Γ⊢id◀a⇒Γ◁A = section Γ⊢A Γ⊢a∷A
  in tySubst Γ◁A⊢B Γ⊢id◀a⇒Γ◁A
...| TmId Γ⊢A _ _ = tyUniv (tmWfCtx Γ⊢A)
...| TmRefl Γ⊢a = let tyJdg u Γ⊢A = tmWfTy Γ⊢a in tyJdg u (TmId Γ⊢A Γ⊢a Γ⊢a)
...| TmJ A a b P _ p = tyRussel (motiveResult A a b P p)
...| TmNat ⊢Γ = tyUniv ⊢Γ
...| TmZero ⊢Γ = tyNat ⊢Γ
...| TmSucc Γ⊢a∷Nat = tmWfTy Γ⊢a∷Nat
...| TmNatElim Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢A[drop2◀SVar1] Γ⊢c∷ℕ = let
    ⊢Γ = tmWfCtx Γ⊢c∷ℕ
    Γ⊢id◀c⇒Γ◁ℕ = section (tyNat ⊢Γ) (Γ⊢c∷ℕ)
  in tySubst Γ◁ℕ⊢A Γ⊢id◀c⇒Γ◁ℕ
...| TmLiftT x = tyUniv (tmWfCtx x)
...| TmQuote t = tyLiftT (tmWfTy t)
...| TmSplice X _ = X
...| TmU x = tyUniv (tmWfCtx x)
...| TmThunk t = tyU (tmWfTy t)
...| TmForce X _ = X
...| TmFree A = tyUniv (tmWfCtx A)
...| TmRet a = tyFree (tmWfTy a)
...| TmBind _ X _ _ = X
...| TmSig₀ Γ = tyUniv Γ
...| TmTuple₀ Γ = tySig₀ Γ
...| TmSig₁ A = tyUniv (tmWfCtx A)
...| TmTuple₁ a = tySig₁ (tmWfTy a)
...| TmFst₁ A _ = A
...| TmSigma A _ = tyUniv (tmWfCtx A)
...| TmPair A B _ _ = tySigma A B
...| TmFst A _ _ = A
...| TmSnd A B p = tySubst B (section A (TmFst A B p))
...| TmSubst Δ⊢a∷A Γ⇒Δ = let
    Δ⊢A = tmWfTy Δ⊢a∷A
  in tySubst Δ⊢A Γ⇒Δ
...| TmUniv ⊢Γ = tyUniv ⊢Γ
...| TmCum p = tyUniv (tmWfCtx p)
...| TmTyConv _ Γ⊢A≡B = proj₂ (tyEqWf Γ⊢A≡B)

-- tyEqWf : Γ ⊢ A ≡ⱼ B → Γ ⊢ A × Γ ⊢ B
tyEqWf (tyEqJdg u Γ⊢A≡B∈u) = let
    Γ⊢A∈u , Γ⊢B∈u = tmEqWf Γ⊢A≡B∈u
  in tyJdg u Γ⊢A∈u , tyJdg u Γ⊢B∈u

-- tmEqWfTy : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ A
tmEqWfTy tm with tm
...| TmEqSym Γ⊢b≡a∷A = tmEqWfTy Γ⊢b≡a∷A
...| TmEqTrans Γ⊢a≡b∷A _ = tmEqWfTy Γ⊢a≡b∷A
...| TmEqLam Γ◁A⊢a≡b∷B = let
    Γ◁A⊢B = tmEqWfTy Γ◁A⊢a≡b∷B
  in tyPi (proj₂ (ctxExtInversion (tmEqWfCtx Γ◁A⊢a≡b∷B))) Γ◁A⊢B
...| TmEqPi eq _ = tyUniv (tmEqWfCtx eq)
...| TmEqCum eq = tyUniv (tmEqWfCtx eq)
...| TmEqApp Γ⊢PiAB Γ⊢f≡g∷PiAB Γ⊢a≡b∷A = let
    Γ⊢A , Γ◁A⊢B = piTyInversion Γ⊢PiAB
    Γ⊢id◀a⇒Γ◁A = section Γ⊢A (proj₁ (tmEqWf Γ⊢a≡b∷A))
  in tySubst Γ◁A⊢B Γ⊢id◀a⇒Γ◁A
...| TmEqId A≡B _ _ = tyUniv (tmEqWfCtx A≡B)
...| TmEqJ A a b P _ p =
  tyRussel (motiveResult (proj₁ (tmEqWf A)) (proj₁ (tmEqWf a)) (proj₁ (tmEqWf b))
                         (proj₁ (tmEqWf P)) (proj₁ (tmEqWf p)))
...| TmEqSucc Γ⊢a≡b∷Nat = let
    ⊢Γ = tmEqWfCtx Γ⊢a≡b∷Nat
  in tyNat ⊢Γ
...| TmEqNatElim Γ◁ℕ⊢A₁≡A₂ Γ⊢a₁≡a₂∷A₁[id◀Z] Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1] Γ⊢c₁≡c₂∷Nat = let
    ⊢Γ = tmEqWfCtx Γ⊢c₁≡c₂∷Nat
    Γ◁ℕ⊢A₁ = proj₁ (tyEqWf Γ◁ℕ⊢A₁≡A₂)
    Γ⊢id◀c₁⇒Γ◁ℕ = section (tyNat ⊢Γ) (proj₁ (tmEqWf Γ⊢c₁≡c₂∷Nat))
  in tySubst Γ◁ℕ⊢A₁ Γ⊢id◀c₁⇒Γ◁ℕ
...| TmEqLiftT e = tyUniv (tmEqWfCtx e)
...| TmEqQuote e = tyLiftT (tmEqWfTy e)
...| TmEqSplice e _ = proj₁ (tyEqWf e)
...| TmEqU e = tyUniv (tmEqWfCtx e)
...| TmEqThunk e = tyU (tmEqWfTy e)
...| TmEqForce X _ = X
...| TmEqFree e = tyUniv (tmEqWfCtx e)
...| TmEqRet e = tyFree (tmEqWfTy e)
...| TmEqBind _ e _ _ = proj₁ (tyEqWf e)
...| TmEqIdSubst _ _ _ Γ⊢γ = tyUniv (sbWfCtx Γ⊢γ)
...| TmEqReflSubst Δ⊢a Γ⊢γ = let tyJdg u Δ⊢A = tmWfTy Δ⊢a
  in tySubst (tyJdg u (TmId Δ⊢A Δ⊢a Δ⊢a)) Γ⊢γ
...| TmEqJSubst t g = tySubst (tmWfTy t) g
...| TmEqNatSubst Γ⊢γ⇒Δ = let
    ⊢Γ = sbWfCtx Γ⊢γ⇒Δ
  in tyUniv ⊢Γ
...| TmEqZeroSubst Γ⊢γ⇒Δ = let
    ⊢Γ = sbWfCtx Γ⊢γ⇒Δ
  in tyNat ⊢Γ
...| TmEqSuccSubst _ Γ⊢γ⇒Δ = let
    ⊢Γ = sbWfCtx Γ⊢γ⇒Δ
  in tyNat ⊢Γ
...| TmEqNatElimSubst Δ⊢NatElim∷A[id◀c] Γ⊢γ⇒Δ = let
    Δ⊢A[id◀c] = tmWfTy Δ⊢NatElim∷A[id◀c]
  in tySubst Δ⊢A[id◀c] Γ⊢γ⇒Δ
...| TmEqLiftTSubst _ g = tyUniv (sbWfCtx g)
...| TmEqQuoteSubst t g = tySubst (tyLiftT (tmWfTy t)) g
...| TmEqSpliceSubst X _ g = tySubst X g
...| TmEqThunkTySubst _ g = tyUniv (sbWfCtx g)
...| TmEqThunkSubst t g = tySubst (tyU (tmWfTy t)) g
...| TmEqForceSubst X _ g = tySubst X g
...| TmEqFreeSubst _ g = tyUniv (sbWfCtx g)
...| TmEqRetSubst a g = tySubst (tyFree (tmWfTy a)) g
...| TmEqBindSubst _ X _ _ g = tySubst X g
...| TmEqIdBeta _ _ _ d = tmWfTy d
...| TmEqNatElimZero Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] = tmWfTy Γ⊢a∷A[id◀Z]
...| TmEqNatElimSucc Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢A[drop2◀SVar1] Γ⊢c∷ℕ = let
    ⊢Γ = tmWfCtx Γ⊢c∷ℕ
    Γ⊢id◀sc⇒Γ◁ℕ = section (tyNat ⊢Γ) (TmSucc Γ⊢c∷ℕ)
  in tySubst Γ◁ℕ⊢A Γ⊢id◀sc⇒Γ◁ℕ
...| TmEqSpliceBeta t = tmWfTy t
...| TmEqForceBeta t = tmWfTy t
...| TmEqBindBeta _ X _ _ = X
...| TmEqUEta X _ = tyU X
...| TmEqSig₁ eq = tyUniv (tmEqWfCtx eq)
...| TmEqTuple₁ a = tySig₁ (tmEqWfTy a)
...| TmEqFst₁ A _ = A
...| TmEqSigma A _ _ = tyUniv (tyWfCtx A)
...| TmEqPair A B _ _ = tySigma A B
...| TmEqFst A _ _ = A
...| TmEqSnd A B p = tySubst B (section A (TmFst A B (proj₁ (tmEqWf p))))
...| TmEqSig₀Subst g = tyUniv (sbWfCtx g)
...| TmEqTuple₀Subst g = tySig₀ (sbWfCtx g)
...| TmEqSig₁Subst _ g = tyUniv (sbWfCtx g)
...| TmEqTuple₁Subst a g = tySubst (tySig₁ (tmWfTy a)) g
...| TmEqSigmaSubst _ _ g = tyUniv (sbWfCtx g)
...| TmEqPairSubst A B _ _ g = tySubst (tySigma A B) g
...| TmEqFst₁Subst A _ g = tySubst A g
...| TmEqFstSubst A _ _ g = tySubst A g
...| TmEqSndSubst A B p g = tySubst (tySubst B (section A (TmFst A B p))) g
...| TmEqFst₁Beta a = tmWfTy a
...| TmEqFstBeta A _ _ _ = A
...| TmEqSndBeta _ _ _ b = tmWfTy b
...| TmEqSig₁Eta A _ = tySig₁ A
...| TmEqSigmaEta A B _ = tySigma A B
...| TmEqSubst Δ⊢a≡b∷A Γ⊢γ₁≡γ₂⇒Δ = let
    Δ⊢A = tmEqWfTy Δ⊢a≡b∷A
    Γ⊢γ₁⇒Δ , _ = sbEqWf Γ⊢γ₁≡γ₂⇒Δ
  in tySubst Δ⊢A Γ⊢γ₁⇒Δ
...| TmEqConv Γ⊢a≡b∷A Γ⊢A≡B = let
    _ , Γ⊢B = tyEqWf Γ⊢A≡B
  in Γ⊢B
...| TmEqSubstId Γ⊢a∷A = tmWfTy Γ⊢a∷A
...| TmEqSubstVarExt Δ⊢Var0∷A Γ⊢γ◀a⇒Δ = let
    Δ⊢A = tmWfTy Δ⊢Var0∷A
  in tySubst Δ⊢A Γ⊢γ◀a⇒Δ
...| TmEqSubstVarDrop Δ⊢VarX∷A Γ⊢dropY⇒Δ = let
    Δ⊢A = tmWfTy Δ⊢VarX∷A
  in tySubst Δ⊢A Γ⊢dropY⇒Δ
...| TmEqLamSubst Δ⊢LamA∷PiAB Γ⊢γ⇒Δ = let
    Δ⊢PiAB = tmWfTy Δ⊢LamA∷PiAB
  in tySubst Δ⊢PiAB Γ⊢γ⇒Δ
...| TmEqPiSubst Δ⊢PiAB∷Ul Γ⊢γ⇒Δ = let
    ⊢Γ = sbWfCtx Γ⊢γ⇒Δ
  in tyUniv ⊢Γ
...| TmEqAppSubst Δ⊢f∙a∷A Γ⊢γ⇒Δ = let
    Δ⊢A = tmWfTy Δ⊢f∙a∷A
  in tySubst Δ⊢A Γ⊢γ⇒Δ
...| TmEqSubstSubst Ξ⊢a∷A Δ⊢δ⇒Ξ Γ⊢γ⇒Δ = tySubst (tmWfTy Ξ⊢a∷A) (SbComp Δ⊢δ⇒Ξ Γ⊢γ⇒Δ)
...| TmEqUSubst Γ⊢γ⇒Δ = let
    ⊢Γ = sbWfCtx Γ⊢γ⇒Δ
  in tyUniv ⊢Γ
...| TmEqPiBeta Γ⊢A Γ◁A⊢b∷B Γ⊢a∷A = let
    Γ◁A⊢B = tmWfTy Γ◁A⊢b∷B
    Γ⊢id◀a⇒Γ◁A = section Γ⊢A Γ⊢a∷A
  in tySubst Γ◁A⊢B Γ⊢id◀a⇒Γ◁A
...| TmEqPiEta Γ⊢f∷PiAB = tmWfTy Γ⊢f∷PiAB

-- tmEqWf : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ a ∷ A × Γ ⊢ b ∷ A
tmEqWf eq with eq
...| TmEqSym Γ⊢b≡a∷A = swap (tmEqWf Γ⊢b≡a∷A)
...| TmEqTrans Γ⊢a≡b∷A Γ⊢b≡c∷A = proj₁₂ (tmEqWf Γ⊢a≡b∷A) (tmEqWf Γ⊢b≡c∷A)
...| TmEqLam Γ◁A⊢a≡b∷B = let
    Γ◁A⊢a∷B , Γ◁A⊢b∷B = tmEqWf Γ◁A⊢a≡b∷B
  in TmLam Γ◁A⊢a∷B , TmLam Γ◁A⊢b∷B
...| TmEqPi Γ⊢A≡B∷Ul₁ Γ◁A⊢C≡D∷Ul₂ = let
    Γ⊢A∷Ul₁ , Γ⊢B∷Ul₁ = tmEqWf Γ⊢A≡B∷Ul₁
    Γ◁A⊢C∷Ul₂ , Γ◁A⊢D∷Ul₂ = tmEqWf Γ◁A⊢C≡D∷Ul₂
    Γ⊢A≡B = tyEqRussel Γ⊢A≡B∷Ul₁
    ⊢Γ = tmWfCtx Γ⊢A∷Ul₁
    ⊢Γ◁A≡Γ◁B = ctxEqExt₂ ⊢Γ (tyRussel Γ⊢A∷Ul₁) (tyRussel Γ⊢B∷Ul₁) Γ⊢A≡B
    Γ◁B⊢D∷Ul₂ = tmStability ⊢Γ◁A≡Γ◁B Γ◁A⊢D∷Ul₂
  in TmPi Γ⊢A∷Ul₁ Γ◁A⊢C∷Ul₂ , TmPi Γ⊢B∷Ul₁ Γ◁B⊢D∷Ul₂
...| TmEqApp Γ⊢PiAB Γ⊢f≡g∷PiAB Γ⊢a≡b∷A = let
    ⊢Γ = tmEqWfCtx Γ⊢f≡g∷PiAB
    Γ⊢f∷PiAB , Γ⊢g∷PiAB = tmEqWf Γ⊢f≡g∷PiAB
    Γ⊢a∷A , Γ⊢b∷A = tmEqWf Γ⊢a≡b∷A
    Γ⊢A , Γ◁A⊢B = piTyInversion Γ⊢PiAB
    Γ⊢a≡b∷Aid = tmEqConv' Γ⊢a≡b∷A (tyEqSubstId Γ⊢A)
    Γ⊢id◀a≡id◀b⇒Γ◁A = sbEqExt₂ (SbId ⊢Γ) Γ⊢A Γ⊢a≡b∷Aid
    Γ⊢fa∷B[id◀a] = TmApp Γ⊢f∷PiAB Γ⊢a∷A
    Γ⊢gb∷B[id◀b] = TmApp Γ⊢g∷PiAB Γ⊢b∷A
    Γ⊢B[id◀a]≡B[id◀b] = tyEqSubst₂ Γ◁A⊢B (section Γ⊢A Γ⊢a∷A) Γ⊢id◀a≡id◀b⇒Γ◁A
    Γ⊢gb∷B[id◀a] = TmTyConv Γ⊢gb∷B[id◀b] (tyEqSym Γ⊢B[id◀a]≡B[id◀b])
  in Γ⊢fa∷B[id◀a] , Γ⊢gb∷B[id◀a]
...| TmEqId A≡B a≡a′ b≡b′ = let
    Γ⊢A , Γ⊢B = tmEqWf A≡B
    Γ⊢a , Γ⊢a′ = tmEqWf a≡a′
    Γ⊢b , Γ⊢b′ = tmEqWf b≡b′
    conv = tyEqRussel A≡B
  in TmId Γ⊢A Γ⊢a Γ⊢b , TmId Γ⊢B (TmTyConv Γ⊢a′ conv) (TmTyConv Γ⊢b′ conv)
...| TmEqJ A≡B a≡a′ b≡b′ P≡Q d≡d′ p≡q = let
    A , B = tmEqWf A≡B
    a , a′ = tmEqWf a≡a′
    b , b′ = tmEqWf b≡b′
    P , Q = tmEqWf P≡Q
    d , d′ = tmEqWf d≡d′
    p , q = tmEqWf p≡q
    conv = tyEqRussel A≡B
    Q′ = TmTyConv Q (tyEqMotive A a A≡B a≡a′)
    q′ = TmTyConv q (tyEqRussel (TmEqId A≡B a≡a′ b≡b′))
    base = motiveResultEq A a a (TmRefl a) P≡Q a≡a′ (tmEqRefl (TmRefl a))
    result = motiveResultEq A a b p P≡Q b≡b′ p≡q
    right = TmJ B (TmTyConv a′ conv) (TmTyConv b′ conv) Q′ (TmTyConv d′ (tyEqRussel base)) q′
  in TmJ A a b P d p , tmTyConv' right (tyEqRussel result)
...| TmEqSucc Γ⊢a≡b∷Nat = let
    Γ⊢a∷Nat , Γ⊢b∷Nat = tmEqWf Γ⊢a≡b∷Nat
  in TmSucc Γ⊢a∷Nat , TmSucc Γ⊢b∷Nat
...| TmEqNatElim {Γ} {A₁} {A₂} {a₁} {a₂} {b₁} {b₂} {c₁} {c₂} Γ◁ℕ⊢A₁≡A₂ Γ⊢a₁≡a₂∷A₁[id◀Z] Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1] Γ⊢c₁≡c₂∷Nat = let
    ⊢Γ = tmEqWfCtx Γ⊢c₁≡c₂∷Nat
    ⊢Γ◁ℕ = tyEqWfCtx Γ◁ℕ⊢A₁≡A₂
    Γ⊢ℕ =  tyNat ⊢Γ
    Γ◁ℕ⊢A₁ , Γ◁ℕ⊢A₂ = tyEqWf Γ◁ℕ⊢A₁≡A₂
    Γ⊢a₁∷A₁[id◀Z] , Γ⊢a₂∷A₁[id◀Z] = tmEqWf Γ⊢a₁≡a₂∷A₁[id◀Z]
    Γ◁ℕ◁A₁⊢b₁∷A₁[drop2◀SVar1] , Γ◁ℕ◁A₁⊢b₂∷A₁[drop2◀SVar1] = tmEqWf Γ◁ℕ◁A₁⊢b₁≡b₂∷A₁[drop2◀SVar1]
    Γ⊢c₁∷Nat , Γ⊢c₂∷Nat = tmEqWf Γ⊢c₁≡c₂∷Nat
    Γ⊢id◀c₁≡id◀c₂⇒Γ◁ℕ = sectionEq Γ⊢ℕ Γ⊢c₁≡c₂∷Nat
    ⊢Γ◁ℕ◁A₁≡Γ◁ℕ◁A₂ = ctxEqExt₂ ⊢Γ◁ℕ Γ◁ℕ⊢A₁ Γ◁ℕ⊢A₂ Γ◁ℕ⊢A₁≡A₂
    Γ⊢A₁[id◀c₁]≡A₂[id◀c₂] = tyEqSubst Γ◁ℕ⊢A₁≡A₂ (section Γ⊢ℕ Γ⊢c₁∷Nat) Γ⊢id◀c₁≡id◀c₂⇒Γ◁ℕ
    Γ◁ℕ◁A₁⊢drop2⇒Γ = SbDropˢ (SbDropˢ (SbId ⊢Γ) Γ⊢ℕ) Γ◁ℕ⊢A₁
    Γ⊢a₂∷A₂[id◀Z] =
      begin
      intro-⟨ section Γ⊢ℕ (TmZero ⊢Γ) ⟩
        (Γ ⊢ idₛ ◀ Zero ⇒ Γ ◁ Nat)
      ⎯⎯⎯⎯⟨ tyEqSubst₁ Γ◁ℕ⊢A₁≡A₂ ⟩
        Γ ⊢ A₁ [ idₛ ◀ Zero ]ₑ ≡ⱼ A₂ [ idₛ ◀ Zero ]ₑ
      ⎯⎯⎯⎯⟨ Tm-TyConv-on Γ⊢a₂∷A₁[id◀Z] ⟩
        (Γ ⊢ a₂ ∷ A₂ [ idₛ ◀ Zero ]ₑ)
      ∎
    Γ◁ℕ◁A₂⊢b₂∷A₂[drop2◀SVar1] =
      begin
      intro-⟨ Γ⊢ℕ ⟩
        (Γ ⊢ Nat)
      ⎯⎯⎯⎯⟨ Tm-Varᶻ ⟩
        Γ ◁ Nat ⊢ Var 0 ∷ Nat [ drop 1 ]ₑ
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqNatSubst (display Γ⊢ℕ)) ⟩
        Γ ◁ Nat ⊢ Var 0 ∷ Nat
      ⎯⎯⎯⎯⟨ Tm-Var-ext Γ◁ℕ⊢A₁ ⟩
        Γ ◁ Nat ◁ A₁ ⊢ Var 1 ∷ Nat [ drop 1 ]ₑ
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqNatSubst (display Γ◁ℕ⊢A₁)) ⟩
        Γ ◁ Nat ◁ A₁ ⊢ Var 1 ∷ Nat
      ⎯⎯⎯⎯⟨ TmSucc ⟩
        Γ ◁ Nat ◁ A₁ ⊢ Succ (Var 1) ∷ Nat
      ⎯⎯⎯⎯⟨ Tm-TyConv-by' (tyEqNatSubst Γ◁ℕ◁A₁⊢drop2⇒Γ) ⟩
        Γ ◁ Nat ◁ A₁ ⊢ Succ (Var 1) ∷ Nat [ drop 2 ]ₑ
      ⎯⎯⎯⎯⟨ Sb-Ext-to Γ◁ℕ◁A₁⊢drop2⇒Γ Γ⊢ℕ ⟩
        Γ ◁ Nat ◁ A₁ ⊢ drop 2 ◀ Succ (Var 1) ⇒ Γ ◁ Nat
      ⎯⎯⎯⎯⟨ tyEqSubst₁ Γ◁ℕ⊢A₁≡A₂ ⟩
        Γ ◁ Nat ◁ A₁ ⊢ A₁ [ drop 2 ◀ Succ (Var 1) ]ₑ ≡ⱼ A₂ [ drop 2 ◀ Succ (Var 1) ]ₑ
      ⎯⎯⎯⎯⟨ tmTyConv Γ◁ℕ◁A₁⊢b₂∷A₁[drop2◀SVar1] ⟩
        (Γ ◁ Nat ◁ A₁ ⊢ b₂ ∷ (A₂ [ drop 2 ◀ Succ (Var 1) ]ₑ))
      ⎯⎯⎯⎯⟨ tmStability ⊢Γ◁ℕ◁A₁≡Γ◁ℕ◁A₂ ⟩
        (Γ ◁ Nat ◁ A₂ ⊢ b₂ ∷ A₂ [ drop 2 ◀ Succ (Var 1) ]ₑ)
      ∎
    Γ⊢NatElim₂∷A₂[id◀c₂] = TmNatElim Γ◁ℕ⊢A₂ Γ⊢a₂∷A₂[id◀Z] Γ◁ℕ◁A₂⊢b₂∷A₂[drop2◀SVar1] Γ⊢c₂∷Nat
  in TmNatElim Γ◁ℕ⊢A₁ Γ⊢a₁∷A₁[id◀Z] Γ◁ℕ◁A₁⊢b₁∷A₁[drop2◀SVar1] Γ⊢c₁∷Nat ,
    TmTyConv Γ⊢NatElim₂∷A₂[id◀c₂] (tyEqSym  Γ⊢A₁[id◀c₁]≡A₂[id◀c₂])
...| TmEqLiftT e = let x , y = tmEqWf e in TmLiftT x , TmLiftT y
...| TmEqQuote e = let t , s = tmEqWf e in TmQuote t , TmQuote s
...| TmEqSplice e h = let
    A , B = tyEqWf e
    t , t′ = tmEqWf h
    t″ = TmTyConv t′ (tyEqFree (tyEqLiftT e))
  in TmSplice A t , tmTyConv' (TmSplice B t″) e
...| TmEqU e = let x , y = tmEqWf e in TmU x , TmU y
...| TmEqThunk e = let t , s = tmEqWf e in TmThunk t , TmThunk s
...| TmEqForce X e = let a , b = tmEqWf e in TmForce X a , TmForce X b
...| TmEqFree e = let a , b = tmEqWf e in TmFree a , TmFree b
...| TmEqRet e = let a , b = tmEqWf e in TmRet a , TmRet b
...| TmEqBind d e p q = let
    A , B = tyEqWf d
    X , Y = tyEqWf e
    t , s = tmEqWf p
    f , g = tmEqWf q
    conv = tyEqPi A d (tyEqSuspend (tyEqSubst₁ e (display A)))
    ret = tyEqFree d
  in TmBind A X t f , tmTyConv' (TmBind B Y (TmTyConv s ret) (TmTyConv g conv)) e
...| TmEqIdSubst Δ⊢A Δ⊢a Δ⊢b Γ⊢γ = let
    conv = tyEqUSubst Γ⊢γ
    Γ⊢Aγ = TmTyConv (TmSubst Δ⊢A Γ⊢γ) conv
  in TmTyConv (TmSubst (TmId Δ⊢A Δ⊢a Δ⊢b) Γ⊢γ) conv ,
     TmId Γ⊢Aγ (TmSubst Δ⊢a Γ⊢γ) (TmSubst Δ⊢b Γ⊢γ)
...| TmEqReflSubst Δ⊢a Γ⊢γ = let
    tyJdg u Δ⊢A = tmWfTy Δ⊢a
    conv = tyEqJdg u (TmEqIdSubst Δ⊢A Δ⊢a Δ⊢a Γ⊢γ)
  in TmSubst (TmRefl Δ⊢a) Γ⊢γ , tmTyConv' (TmRefl (TmSubst Δ⊢a Γ⊢γ)) conv
...| TmEqJSubst t g = let
    _ , _ , A , a , b , P , d , p , steps = jTmInversion t
    Aγ , aγ , bγ , Pγ , dγ , pγ = jSubstArgs A a b P d p g
    result = tyEqRussel (motiveResultSubst A a b P p g)
    right = tmTyConv' (TmJ Aγ aγ bγ Pγ dγ pγ) result
  in TmSubst t g , convertTm (substConversion g steps) right
...| TmEqNatSubst Γ⊢γ⇒Δ = let
    ⊢Γ = sbWfCtx Γ⊢γ⇒Δ
    ⊢Δ = sbWfCodomain Γ⊢γ⇒Δ
    Γ⊢Nat∷U[γ] = TmSubst (TmNat ⊢Δ) Γ⊢γ⇒Δ
  in TmTyConv Γ⊢Nat∷U[γ] (tyEqUSubst Γ⊢γ⇒Δ) , TmNat ⊢Γ
...| TmEqZeroSubst Γ⊢γ⇒Δ = let
    ⊢Γ = sbWfCtx Γ⊢γ⇒Δ
    ⊢Δ = sbWfCodomain Γ⊢γ⇒Δ
    Γ⊢Zero∷Nat[γ] = TmSubst (TmZero ⊢Δ) Γ⊢γ⇒Δ
  in TmTyConv Γ⊢Zero∷Nat[γ] (tyEqNatSubst Γ⊢γ⇒Δ) , TmZero ⊢Γ
...| TmEqSuccSubst Δ⊢Succ-a∷Nat Γ⊢γ⇒Δ = let
    Δ⊢a∷Nat , _ = succTmInversion Δ⊢Succ-a∷Nat
    Γ⊢Nat[γ]≡Nat = tyEqNatSubst Γ⊢γ⇒Δ
    Γ⊢a[γ]∷Nat[γ] = TmSubst Δ⊢a∷Nat Γ⊢γ⇒Δ
    Γ⊢a[γ]∷Nat = TmTyConv Γ⊢a[γ]∷Nat[γ] Γ⊢Nat[γ]≡Nat
    Γ⊢Succ-a[γ]∷Nat[γ] = TmSubst Δ⊢Succ-a∷Nat Γ⊢γ⇒Δ
  in TmTyConv Γ⊢Succ-a[γ]∷Nat[γ] Γ⊢Nat[γ]≡Nat , TmSucc Γ⊢a[γ]∷Nat
...| TmEqNatElimSubst {Δ} {A} {a} {b} {c} {Γ} {γ} Δ⊢NatElim∷A[id◀c] Γ⊢γ⇒Δ = let
    ⊢Γ = sbWfCtx Γ⊢γ⇒Δ
    ⊢Δ = sbWfCodomain Γ⊢γ⇒Δ
    Δ◁ℕ⊢A , Δ⊢a∷A[id◀Z] , Δ◁ℕ◁A⊢b∷A[drop2◀SVar1] , Δ⊢c∷Nat , _ = natElimTmInversion Δ⊢NatElim∷A[id◀c]
    Γ⊢ℕ[γ]≡ℕ = tyEqNatSubst Γ⊢γ⇒Δ
    Δ⊢ℕ = tyNat ⊢Δ
    Γ⊢ℕ = tyNat ⊢Γ
    ⊢Γ◁ℕ[γ]≡Γ◁ℕ = ctxEqExt₂ ⊢Γ (tySubst Δ⊢ℕ Γ⊢γ⇒Δ) Γ⊢ℕ  Γ⊢ℕ[γ]≡ℕ
    Γ⊢id⇒Γ = SbId ⊢Γ
    Γ⊢c[γ]∷ℕ = TmTyConv (TmSubst Δ⊢c∷Nat Γ⊢γ⇒Δ) Γ⊢ℕ[γ]≡ℕ
    Γ◁ℕ⊢lift-γ⇒Δ◁ℕ = sbStability ⊢Γ◁ℕ[γ]≡Γ◁ℕ (liftSb Γ⊢γ⇒Δ Δ⊢ℕ)
    Γ◁ℕ◁A[lift-γ]⊢lift-lift-γ⇒Δ◁ℕ◁A = liftSb Γ◁ℕ⊢lift-γ⇒Δ◁ℕ Δ◁ℕ⊢A
    Γ◁ℕ⊢A[lift-γ] = tySubst Δ◁ℕ⊢A Γ◁ℕ⊢lift-γ⇒Δ◁ℕ
    Γ◁ℕ◁A[lift-γ]⊢SVar1∷ℕ = TmSucc (natVarˢ (natVarᶻ ⊢Γ) Γ◁ℕ⊢A[lift-γ])
    Γ◁ℕ◁A[lift-γ]⊢drop1⇒Γ◁ℕ = display Γ◁ℕ⊢A[lift-γ]
    Δ◁ℕ◁A⊢drop2⇒Δ = drop2 Δ⊢ℕ Δ◁ℕ⊢A
    Δ◁ℕ⊢SVar0∷ℕ = TmSucc (natVarᶻ ⊢Δ)
    Δ◁ℕ⊢SVar0∷ℕ[drop1] = TmTyConv Δ◁ℕ⊢SVar0∷ℕ (tyEqSym (tyEqNatSubst (display Δ⊢ℕ)))
    Δ◁ℕ◁A⊢SVar1∷ℕ = TmSucc (natVarˢ (natVarᶻ ⊢Δ) Δ◁ℕ⊢A)
    Δ◁ℕ◁A⊢SVar1∷ℕ[drop2] = TmTyConv Δ◁ℕ◁A⊢SVar1∷ℕ (tyEqSym (tyEqNatSubst Δ◁ℕ◁A⊢drop2⇒Δ))
    Γ◁ℕ◁A[lift-γ]⊢drop2◀SVar1⇒Γ◁ℕ = sbExtNat (drop2 Γ⊢ℕ Γ◁ℕ⊢A[lift-γ]) Γ◁ℕ◁A[lift-γ]⊢SVar1∷ℕ
    Δ◁ℕ◁A⊢drop2◀SVar1⇒Δ◁ℕ = sbExtNat Δ◁ℕ◁A⊢drop2⇒Δ Δ◁ℕ◁A⊢SVar1∷ℕ
    Δ◁ℕ⊢drop1◀SVar0⇒Δ◁ℕ = sbExtNat (display Δ⊢ℕ) Δ◁ℕ⊢SVar0∷ℕ
    Γ◁ℕ⊢drop1◀SVar0⇒Γ◁ℕ = sbExtNat (display Γ⊢ℕ) (TmSucc (natVarᶻ ⊢Γ))

    Γ⊢Z[γ]≡Z∷Nat[id] = TmEqConv (TmEqZeroSubst Γ⊢γ⇒Δ) (tyEqSym (tyEqNatSubst Γ⊢id⇒Γ))
    Δ⊢id◀Z⇒Δ◁ℕ = section Δ⊢ℕ (TmZero ⊢Δ)
    Γ⊢id◀Z⇒Γ◁ℕ = section Γ⊢ℕ (TmZero ⊢Γ)

    open TyEqReason
    open SbEqReason
    open TmHEqReason

    Γ◁ℕ⊢SVar0≡SVar0[lift-γ]∷ℕ[drop1] =
      Γ ◁ Nat ⊢begin-heqₗ
        Succ (Var 0) ∷ Nat [ drop 1 ]ₑ
      heq-≡⟨∷ tyEqNatSubst (display Γ⊢ℕ) ∷⟩
        Succ (Var 0) ∷ Nat
      heq-≡⟨∣ hTmEqSuccEqᵣ (HTmEqₗ (tyEqNatSubst Γ◁ℕ⊢lift-γ⇒Δ◁ℕ) (TmEqSubstVarExt (natVarᶻ ⊢Δ) Γ◁ℕ⊢lift-γ⇒Δ◁ℕ)) ∙⟨
        Succ (Var 0 [ lift 𝕠 γ ]ₑ) ∷ Nat [ lift 𝕠 γ ]ₑ
      heq-≡⟨∷ tyEqNatSubst Γ◁ℕ⊢lift-γ⇒Δ◁ℕ ∷⟩
        Succ (Var 0 [ lift 𝕠 γ ]ₑ) ∷ Nat
      heq-≡⟨  TmEqSuccSubst Δ◁ℕ⊢SVar0∷ℕ Γ◁ℕ⊢lift-γ⇒Δ◁ℕ  ⟨∣ (tyNat (ctxExt Γ⊢ℕ)) ∣
        Succ (Var 0) [ lift 𝕠 γ ]ₑ ∷ Nat
      ∎

    Γ⊢id◀Z∘γ≡lift-γ∘id◀Z⇒Δ◁ℕ =
      Γ ⊢begin-sb
        idₛ ◀ Zero ∘ γ
      sb-≡⟨ liftSectionCommute Γ⊢γ⇒Δ Δ⊢ℕ (TmZero ⊢Δ) ⟨
        lift 𝕠 γ ∘ idₛ ◀ Zero [ γ ]ₑ
      sb-≡⟨ sbEqComp₂ Γ◁ℕ⊢lift-γ⇒Δ◁ℕ (sbEqExt₂ (SbId ⊢Γ) Γ⊢ℕ Γ⊢Z[γ]≡Z∷Nat[id]) ⟩∣
        lift 𝕠 γ ∘ idₛ ◀ Zero
      ∎⇒ Δ ◁ Nat

    Γ◁ℕ⊢drop1◀SVar0∘lift-γ≡lift-γ∘drop1◀SVar0⇒Δ◁ℕ =
      Γ ◁ Nat ⊢begin-sb
        drop 1 ◀ Succ (Var 0) ∘ lift 𝕠 γ
      sb-≡⟨ sbEqStability ⊢Γ◁ℕ[γ]≡Γ◁ℕ (liftComm Γ⊢γ⇒Δ Δ⊢ℕ Δ◁ℕ⊢SVar0∷ℕ[drop1]) ⟩
        lift 𝕠 γ ∘ drop 1 ◀ Succ (Var 0) [ lift 𝕠 γ ]ₑ
      sb-≡⟨ sbEqComp₂ Γ◁ℕ⊢lift-γ⇒Δ◁ℕ (sbEqExt₂ (display Γ⊢ℕ)Γ⊢ℕ (TmEqSym Γ◁ℕ⊢SVar0≡SVar0[lift-γ]∷ℕ[drop1])) ⟩∣
        lift 𝕠 γ ∘ drop 1 ◀ Succ (Var 0)
      ∎⇒ Δ ◁ Nat

    Γ◁ℕ◁A[lift-γ]⊢drop2◀SVar1∘lift-lift-γ≡lift-γ∘drop2◀SVar1⇒Δ◁ℕ =
       Γ ◁ Nat ◁ A [ lift 𝕠 γ ]ₑ ⊢begin-sb
        drop 2 ◀ Succ (Var 1) ∘ lift 𝕠 (lift 𝕠 γ)
      sb-≡⟨ sbEqComp₁ (drop2SucExpEq Δ◁ℕ⊢A) Γ◁ℕ◁A[lift-γ]⊢lift-lift-γ⇒Δ◁ℕ◁A ⟩
        drop 1 ◀ Succ (Var 0) ∘ drop 1 ∘ lift 𝕠 (lift 𝕠 γ)
      sb-≡⟨ SbEqCompAssoc Δ◁ℕ⊢drop1◀SVar0⇒Δ◁ℕ (display Δ◁ℕ⊢A) Γ◁ℕ◁A[lift-γ]⊢lift-lift-γ⇒Δ◁ℕ◁A ⟩
        drop 1 ◀ Succ (Var 0) ∘ (drop 1 ∘ lift 𝕠 (lift 𝕠 γ))
      sb-≡⟨ sbEqComp₂ Δ◁ℕ⊢drop1◀SVar0⇒Δ◁ℕ (liftDropComm Γ◁ℕ⊢lift-γ⇒Δ◁ℕ Δ◁ℕ⊢A) ⟩
        drop 1 ◀ Succ (Var 0) ∘ (lift 𝕠 γ ∘ drop 1)
      sb-≡⟨ SbEqCompAssoc Δ◁ℕ⊢drop1◀SVar0⇒Δ◁ℕ Γ◁ℕ⊢lift-γ⇒Δ◁ℕ Γ◁ℕ◁A[lift-γ]⊢drop1⇒Γ◁ℕ ⟨
        drop 1 ◀ Succ (Var 0) ∘ lift 𝕠 γ ∘ drop 1
      sb-≡⟨ sbEqComp₁ Γ◁ℕ⊢drop1◀SVar0∘lift-γ≡lift-γ∘drop1◀SVar0⇒Δ◁ℕ Γ◁ℕ◁A[lift-γ]⊢drop1⇒Γ◁ℕ ⟩
        lift 𝕠 γ ∘ drop 1 ◀ Succ (Var 0) ∘ drop 1
      sb-≡⟨ SbEqCompAssoc Γ◁ℕ⊢lift-γ⇒Δ◁ℕ Γ◁ℕ⊢drop1◀SVar0⇒Γ◁ℕ Γ◁ℕ◁A[lift-γ]⊢drop1⇒Γ◁ℕ ⟩
        lift 𝕠 γ ∘ (drop 1 ◀ Succ (Var 0) ∘ drop 1)
      sb-≡⟨ sbEqComp₂ Γ◁ℕ⊢lift-γ⇒Δ◁ℕ (drop2SucExpEq Γ◁ℕ⊢A[lift-γ]) ⟨∣
        lift 𝕠 γ ∘ drop 2 ◀ Succ (Var 1)
      ∎⇒ Δ ◁ Nat

    Γ⊢a[γ]∷A[lift-γ][id◀Z] =
      begin
        intro-⟨ Δ⊢a∷A[id◀Z] ⟩
        (Δ ⊢ a ∷ A [ idₛ ◀ Zero ]ₑ)
      ⎯⎯⎯⎯⟨ Tm-Subst-by Γ⊢γ⇒Δ ⟩
        (Γ ⊢ a [ γ ]ₑ ∷ A [ idₛ ◀ Zero ]ₑ [ γ ]ₑ)
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqSubstSubst Δ◁ℕ⊢A Δ⊢id◀Z⇒Δ◁ℕ  Γ⊢γ⇒Δ) ⟩
        (Γ ⊢ a [ γ ]ₑ ∷ A [ idₛ ◀ Zero ∘ γ ]ₑ)
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqSubst₂ Δ◁ℕ⊢A (SbComp Δ⊢id◀Z⇒Δ◁ℕ Γ⊢γ⇒Δ) Γ⊢id◀Z∘γ≡lift-γ∘id◀Z⇒Δ◁ℕ) ⟩
        (Γ ⊢ a [ γ ]ₑ ∷ A [ lift 𝕠 γ ∘ idₛ ◀ Zero ]ₑ)
      ⎯⎯⎯⎯⟨ Tm-TyConv-by' (tyEqSubstSubst Δ◁ℕ⊢A Γ◁ℕ⊢lift-γ⇒Δ◁ℕ Γ⊢id◀Z⇒Γ◁ℕ) ⟩
        (Γ ⊢ a [ γ ]ₑ ∷ A [ lift 𝕠 γ ]ₑ [ idₛ ◀ Zero ]ₑ)
      ∎

    Γ◁ℕ◁A[lift-γ]⊢b[lift-lift-γ]∷A[lift-γ][drop2◀SVar1] =
      begin
        intro-⟨ Δ◁ℕ◁A⊢b∷A[drop2◀SVar1] ⟩
          Δ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ
        ⎯⎯⎯⎯⟨ Tm-Subst-by Γ◁ℕ◁A[lift-γ]⊢lift-lift-γ⇒Δ◁ℕ◁A  ⟩
          Γ ◁ Nat ◁ A [ lift 𝕠 γ ]ₑ ⊢ b [ lift 𝕠 (lift 𝕠 γ) ]ₑ ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ [ lift 𝕠 (lift 𝕠 γ) ]ₑ
        ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqSubstSubst  Δ◁ℕ⊢A Δ◁ℕ◁A⊢drop2◀SVar1⇒Δ◁ℕ Γ◁ℕ◁A[lift-γ]⊢lift-lift-γ⇒Δ◁ℕ◁A) ⟩
          Γ ◁ Nat ◁ A [ lift 𝕠 γ ]ₑ ⊢ b [ lift 𝕠 (lift 𝕠 γ) ]ₑ ∷ A [ drop 2 ◀ Succ (Var 1) ∘ lift 𝕠 (lift 𝕠 γ) ]ₑ
        ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqSubst₂ Δ◁ℕ⊢A (SbComp Δ◁ℕ◁A⊢drop2◀SVar1⇒Δ◁ℕ Γ◁ℕ◁A[lift-γ]⊢lift-lift-γ⇒Δ◁ℕ◁A) Γ◁ℕ◁A[lift-γ]⊢drop2◀SVar1∘lift-lift-γ≡lift-γ∘drop2◀SVar1⇒Δ◁ℕ) ⟩
          Γ ◁ Nat ◁ A [ lift 𝕠 γ ]ₑ ⊢ b [ lift 𝕠 (lift 𝕠 γ) ]ₑ ∷ A [ lift 𝕠 γ ∘ drop 2 ◀ Succ (Var 1) ]ₑ
        ⎯⎯⎯⎯⟨ Tm-TyConv-by' (tyEqSubstSubst Δ◁ℕ⊢A Γ◁ℕ⊢lift-γ⇒Δ◁ℕ Γ◁ℕ◁A[lift-γ]⊢drop2◀SVar1⇒Γ◁ℕ) ⟩
          Γ ◁ Nat ◁ A [ lift 𝕠 γ ]ₑ ⊢ b [ lift 𝕠 (lift 𝕠 γ) ]ₑ ∷ A [ lift 𝕠 γ ]ₑ [ drop 2 ◀ Succ (Var 1) ]ₑ
     ∎

    natElim = TmNatElim Γ◁ℕ⊢A[lift-γ] Γ⊢a[γ]∷A[lift-γ][id◀Z] Γ◁ℕ◁A[lift-γ]⊢b[lift-lift-γ]∷A[lift-γ][drop2◀SVar1] Γ⊢c[γ]∷ℕ
    Γ⊢NatElim[γ]∷A[id◀c][γ] =
      begin
        intro-⟨ natElim ⟩
        (Γ ⊢ NatElim (A [ lift 𝕠 γ ]ₑ) (a [ γ ]ₑ) (b [ lift 𝕠 (lift 𝕠 γ) ]ₑ) (c [ γ ]ₑ) ∷ A [ lift 𝕠 γ ]ₑ [ idₛ ◀ c [ γ ]ₑ ]ₑ)
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqSubstSubst Δ◁ℕ⊢A  Γ◁ℕ⊢lift-γ⇒Δ◁ℕ (section Γ⊢ℕ Γ⊢c[γ]∷ℕ)) ⟩
        (Γ ⊢ NatElim (A [ lift 𝕠 γ ]ₑ) (a [ γ ]ₑ) (b [ lift 𝕠 (lift 𝕠 γ) ]ₑ) (c [ γ ]ₑ) ∷ A [ lift 𝕠 γ ∘ idₛ ◀ c [ γ ]ₑ ]ₑ)
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqSubst₂ Δ◁ℕ⊢A (SbComp (liftSb Γ⊢γ⇒Δ Δ⊢ℕ) (section (tySubst Δ⊢ℕ Γ⊢γ⇒Δ) (TmSubst Δ⊢c∷Nat Γ⊢γ⇒Δ))) (liftSectionCommute Γ⊢γ⇒Δ Δ⊢ℕ Δ⊢c∷Nat)) ⟩
        (Γ ⊢ NatElim (A [ lift 𝕠 γ ]ₑ) (a [ γ ]ₑ) (b [ lift 𝕠 (lift 𝕠 γ) ]ₑ) (c [ γ ]ₑ) ∷ A [ idₛ ◀ c ∘ γ ]ₑ)
      ⎯⎯⎯⎯⟨ Tm-TyConv-by' (tyEqSubstSubst Δ◁ℕ⊢A (section Δ⊢ℕ Δ⊢c∷Nat) Γ⊢γ⇒Δ) ⟩
        (Γ ⊢ NatElim (A [ lift 𝕠 γ ]ₑ) (a [ γ ]ₑ) (b [ lift 𝕠 (lift 𝕠 γ) ]ₑ) (c [ γ ]ₑ) ∷ A [ idₛ ◀ c ]ₑ [ γ ]ₑ)
      ∎
  in TmSubst Δ⊢NatElim∷A[id◀c] Γ⊢γ⇒Δ , Γ⊢NatElim[γ]∷A[id◀c][γ]
...| TmEqLiftTSubst X g =
  TmTyConv (TmSubst (TmLiftT X) g) (tyEqUSubst g) , TmLiftT (TmTyConv (TmSubst X g) (tyEqUSubst g))
...| TmEqQuoteSubst t g =
  TmSubst (TmQuote t) g , tmTyConv' (TmQuote (TmSubst t g)) (tyEqLiftTSubst (tmWfTy t) g)
...| TmEqSpliceSubst X a g =
  TmSubst (TmSplice X a) g , TmSplice (tySubst X g) (TmTyConv (TmSubst a g) (tyEqSpliceInputSubst X g))
...| TmEqThunkTySubst X g =
  TmTyConv (TmSubst (TmU X) g) (tyEqUSubst g) , TmU (TmTyConv (TmSubst X g) (tyEqUSubst g))
...| TmEqThunkSubst t g =
  TmSubst (TmThunk t) g , tmTyConv' (TmThunk (TmSubst t g)) (tyEqUSuspend (tmWfTy t) g)
...| TmEqForceSubst X a g =
  TmSubst (TmForce X a) g , TmForce (tySubst X g) (TmTyConv (TmSubst a g) (tyEqUSuspend X g))
...| TmEqFreeSubst A g =
  TmTyConv (TmSubst (TmFree A) g) (tyEqUSubst g) , TmFree (TmTyConv (TmSubst A g) (tyEqUSubst g))
...| TmEqRetSubst a g =
  TmSubst (TmRet a) g , tmTyConv' (TmRet (TmSubst a g)) (tyEqFreeSubst (tmWfTy a) g)
...| TmEqBindSubst A X t k g = let
    t′ = TmTyConv (TmSubst t g) (tyEqFreeSubst A g)
    k′ = TmTyConv (TmSubst k g) (tyEqContSubst A X g)
  in TmSubst (TmBind A X t k) g , TmBind (tySubst A g) (tySubst X g) t′ k′
...| TmEqIdBeta A a P d = TmJ A a a P d (TmRefl a) , d
...| TmEqNatElimZero Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] = let
    ⊢Γ = tmWfCtx Γ⊢a∷A[id◀Z]
    Γ⊢Zero∷ℕ = TmZero ⊢Γ
  in TmNatElim Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] Γ⊢Zero∷ℕ , Γ⊢a∷A[id◀Z]
...| TmEqNatElimSucc {Γ} {A} {a} {b} {c} Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢A[drop2◀SVar1] Γ⊢c∷ℕ = let
    Γ⊢ℕ = tmWfTy Γ⊢c∷ℕ
    ⊢Γ = tmWfCtx Γ⊢c∷ℕ
    ⊢Γ◁ℕ = ctxExt Γ⊢ℕ
    Γ⊢sc∷ℕ = TmSucc Γ⊢c∷ℕ
    Γ⊢id◀c⇒Γ◁ℕ = section Γ⊢ℕ Γ⊢c∷ℕ
    Γ⊢NatElim-c∷A[id◀c] = TmNatElim Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢A[drop2◀SVar1] Γ⊢c∷ℕ
    Γ⊢id◀c◀NatElim-c⇒Γ◁ℕ◁A = SbExt Γ⊢id◀c⇒Γ◁ℕ Γ◁ℕ⊢A Γ⊢NatElim-c∷A[id◀c]
    Γ◁ℕ◁A⊢SVar1∷ℕ = TmSucc (natVarˢ (natVarᶻ ⊢Γ) Γ◁ℕ⊢A)
    Γ◁ℕ◁A⊢drop2⇒Γ = drop2 Γ⊢ℕ Γ◁ℕ⊢A
    Γ◁ℕ◁A⊢drop2◀SVar1⇒Γ◁ℕ = sbExtNat Γ◁ℕ◁A⊢drop2⇒Γ  Γ◁ℕ◁A⊢SVar1∷ℕ
    varEq = varSbˢ Γ⊢id◀c⇒Γ◁ℕ (tyNat ⊢Γ◁ℕ) (natVarᶻ ⊢Γ) Γ◁ℕ⊢A Γ⊢NatElim-c∷A[id◀c] (TmEqSubstVarExt (natVarᶻ ⊢Γ)  Γ⊢id◀c⇒Γ◁ℕ)
    open SbEqReason
    open TmHEqReason

    extEq =
      Γ ⊢begin-heqᵣ
        Succ (Var 1) [ idₛ ◀ c ◀ NatElim A a b c ]ₑ ∷ Nat
      heq-≡⟨ TmEqSuccSubst Γ◁ℕ◁A⊢SVar1∷ℕ Γ⊢id◀c◀NatElim-c⇒Γ◁ℕ◁A ⟩
        Succ (Var 1 [ idₛ ◀ c ◀ NatElim A a b c ]ₑ) ∷ Nat
      heq-≡⟨ TmEqSucc (TmEqConv varEq (tyEqNatSubst Γ⊢id◀c⇒Γ◁ℕ)) ⟩
        Succ c ∷ Nat
      heq-≡⟨∷ tyEqNatSubst (SbComp Γ◁ℕ◁A⊢drop2⇒Γ Γ⊢id◀c◀NatElim-c⇒Γ◁ℕ◁A) ∷⟨∣
        Γ⊢sc∷ℕ
      ⟨∎∷ Nat [ drop 2 ∘ idₛ ◀ c ◀ NatElim A a b c ]ₑ
    sbEq =
      Γ ⊢begin-sb
        drop 2 ◀ Succ (Var 1) ∘ idₛ ◀ c ◀ NatElim A a b c
      sb-≡⟨ SbEqExtComp Γ◁ℕ◁A⊢drop2◀SVar1⇒Γ◁ℕ Γ⊢id◀c◀NatElim-c⇒Γ◁ℕ◁A ⟩
        (drop 2 ∘ idₛ ◀ c ◀ NatElim A a b c) ◀ Succ (Var 1) [ idₛ ◀ c ◀ NatElim A a b c ]ₑ
      sb-≡⟨ SbEqExt (drop2Ext2Eq Γ⊢id◀c◀NatElim-c⇒Γ◁ℕ◁A) Γ⊢ℕ extEq ⟩∣
        idₛ ◀ Succ c
      ∎⇒ Γ ◁ Nat
  in TmNatElim Γ◁ℕ⊢A Γ⊢a∷A[id◀Z] Γ◁ℕ◁A⊢A[drop2◀SVar1] Γ⊢sc∷ℕ , (
    begin
      intro-⟨ Γ◁ℕ◁A⊢A[drop2◀SVar1] ⟩
      Γ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ
      ⎯⎯⎯⎯⟨ Tm-Subst-by Γ⊢id◀c◀NatElim-c⇒Γ◁ℕ◁A ⟩
      Γ ⊢ b [ idₛ ◀ c ◀ NatElim A a b c ]ₑ ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ [ idₛ ◀ c ◀ NatElim A a b c ]ₑ
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqSubstSubst Γ◁ℕ⊢A Γ◁ℕ◁A⊢drop2◀SVar1⇒Γ◁ℕ Γ⊢id◀c◀NatElim-c⇒Γ◁ℕ◁A) ⟩
      Γ ⊢ b [ idₛ ◀ c ◀ NatElim A a b c ]ₑ ∷ A [ drop 2 ◀ Succ (Var 1) ∘ idₛ ◀ c ◀ NatElim A a b c ]ₑ
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqSubst₂ Γ◁ℕ⊢A (SbComp Γ◁ℕ◁A⊢drop2◀SVar1⇒Γ◁ℕ Γ⊢id◀c◀NatElim-c⇒Γ◁ℕ◁A) sbEq) ⟩
      Γ ⊢ b [ idₛ ◀ c ◀ NatElim A a b c ]ₑ ∷ A [ idₛ ◀ Succ c ]ₑ
    ∎)
...| TmEqSpliceBeta t = TmSplice (tmWfTy t) (TmRet (TmQuote t)) , t
...| TmEqForceBeta t = TmForce (tmWfTy t) (TmThunk t) , t
...| TmEqBindBeta A X a k =
  TmBind A X (TmRet a) k , TmForce X (TmTyConv (TmApp k a) (forgetSuspendedArg A X a))
...| TmEqUEta X a = a , TmThunk (TmForce X a)
...| TmEqSig₁ eq = let A , B = tmEqWf eq in TmSig₁ A , TmSig₁ B
...| TmEqTuple₁ eq = let a , b = tmEqWf eq in TmTuple₁ a , TmTuple₁ b
...| TmEqFst₁ A eq = let p , q = tmEqWf eq in TmFst₁ A p , TmFst₁ A q
...| TmEqSigma A dom cod = let
    a , b = tmEqWf dom
    c , d = tmEqWf cod
    change = ctxEqExt₂ (tyWfCtx A) A (tyRussel b) (tyEqRussel dom)
  in TmSigma a c , TmSigma b (tmStability change d)
...| TmEqPair A B eq₁ eq₂ = let
    a , a′ = tmEqWf eq₁
    b , b′ = tmEqWf eq₂
  in TmPair A B a b , TmPair A B a′ (TmTyConv b′ (fiberEq A B a eq₁))
...| TmEqFst A B eq = let p , q = tmEqWf eq in TmFst A B p , TmFst A B q
...| TmEqSnd A B eq = let
    p , q = tmEqWf eq
    conv = fiberEq A B (TmFst A B p) (TmEqFst A B eq)
  in TmSnd A B p , tmTyConv' (TmSnd A B q) conv
...| TmEqSig₀Subst g = TmTyConv (TmSubst (TmSig₀ (sbWfCodomain g)) g) (tyEqUSubst g) , TmSig₀ (sbWfCtx g)
...| TmEqTuple₀Subst g =
  TmTyConv (TmSubst (TmTuple₀ (sbWfCodomain g)) g) (tyEqSig₀Subst g) , TmTuple₀ (sbWfCtx g)
...| TmEqSig₁Subst A g = TmTyConv (TmSubst (TmSig₁ A) g) (tyEqUSubst g) ,
                          TmSig₁ (TmTyConv (TmSubst A g) (tyEqUSubst g))
...| TmEqTuple₁Subst a g =
  TmSubst (TmTuple₁ a) g , tmTyConv' (TmTuple₁ (TmSubst a g)) (tyEqSig₁Subst (tmWfTy a) g)
...| TmEqSigmaSubst A B g = let
    l = liftSb g (tyRussel A)
    a = TmTyConv (TmSubst A g) (tyEqUSubst g)
    b = TmTyConv (TmSubst B l) (tyEqUSubst l)
  in TmTyConv (TmSubst (TmSigma A B) g) (tyEqUSubst g) , TmSigma a b
...| TmEqPairSubst A B a b g = let
    b′ = tmTyConv' (TmSubst b g) (fiberSubst g A B a)
    pair = TmPair (tySubst A g) (tySubst B (liftSb g A)) (TmSubst a g) b′
  in TmSubst (TmPair A B a b) g , tmTyConv' pair (tyEqSigmaSubst A B g)
...| TmEqFst₁Subst A p g =
  TmSubst (TmFst₁ A p) g , TmFst₁ (tySubst A g) (TmTyConv (TmSubst p g) (tyEqSig₁Subst A g))
...| TmEqFstSubst A B p g = let
    q = TmTyConv (TmSubst p g) (tyEqSigmaSubst A B g)
  in TmSubst (TmFst A B p) g , TmFst (tySubst A g) (tySubst B (liftSb g A)) q
...| TmEqSndSubst A B p g = let
    D = tySubst A g
    C = tySubst B (liftSb g A)
    q = TmTyConv (TmSubst p g) (tyEqSigmaSubst A B g)
    f = TmFst A B p
    conv = tyEqTrans (tyEqSym (fiberSubst g A B f)) (fiberEq D C (TmSubst f g) (TmEqFstSubst A B p g))
  in TmSubst (TmSnd A B p) g , tmTyConv' (TmSnd D C q) conv
...| TmEqFst₁Beta a = TmFst₁ (tmWfTy a) (TmTuple₁ a) , a
...| TmEqFstBeta A B a b = TmFst A B (TmPair A B a b) , a
...| TmEqSndBeta A B a b = let
    pair = TmPair A B a b
    eq = fiberEq A B (TmFst A B pair) (TmEqFstBeta A B a b)
  in TmTyConv (TmSnd A B pair) eq , b
...| TmEqSig₁Eta A p = p , TmTuple₁ (TmFst₁ A p)
...| TmEqSigmaEta A B p = p , TmPair A B (TmFst A B p) (TmSnd A B p)
...| TmEqSubst Δ⊢a≡b∷A Γ⊢γ₁≡γ₂⇒Δ = let
    Δ⊢A = tmEqWfTy Δ⊢a≡b∷A
    Δ⊢a∷A , Δ⊢b∷A = tmEqWf Δ⊢a≡b∷A
    Γ⊢γ₁⇒Δ , Γ⊢γ₂⇒Δ = sbEqWf Γ⊢γ₁≡γ₂⇒Δ
    Γ⊢a∷Aγ₁ = TmSubst Δ⊢a∷A Γ⊢γ₁⇒Δ
    Γ⊢b∷Aγ₂ = TmSubst Δ⊢b∷A Γ⊢γ₂⇒Δ
    Γ⊢Aγ₁≡Aγ₂ = tyEqSubst₂ Δ⊢A Γ⊢γ₁⇒Δ Γ⊢γ₁≡γ₂⇒Δ
    Γ⊢b∷Aγ₁ = TmTyConv Γ⊢b∷Aγ₂ (tyEqSym Γ⊢Aγ₁≡Aγ₂)
  in Γ⊢a∷Aγ₁ , Γ⊢b∷Aγ₁
...| TmEqCum eq = let p , q = tmEqWf eq in TmCum p , TmCum q
...| TmEqConv Γ⊢a≡b∷A Γ⊢A≡B = let
    Γ⊢a∷A , Γ⊢b∷A = tmEqWf Γ⊢a≡b∷A
  in TmTyConv Γ⊢a∷A Γ⊢A≡B , TmTyConv Γ⊢b∷A Γ⊢A≡B
...| TmEqSubstId Γ⊢a∷A = let
    Γ⊢A = tmWfTy Γ⊢a∷A
    Γ⊢aid∷Aid = TmSubst Γ⊢a∷A (SbId (tmWfCtx Γ⊢a∷A))
    Γ⊢Aid≡A = tyEqSubstId Γ⊢A
    Γ⊢aid∷A = TmTyConv Γ⊢aid∷Aid Γ⊢Aid≡A
  in Γ⊢aid∷A , Γ⊢a∷A
...| TmEqSubstVarExt {Δ = Δ} {A = A} {Γ = Γ} {γ = γ} {a = a} Δ⊢Var0∷A Γ⊢γ◀a⇒Δ = let
    ctxExtInv Δ₁ B₁ Δ₁⊢B₁ ⊢Δ≡Δ₁◁B₁ , Γ⊢γ⇒Δ₁ , Γ⊢a∷B₁[γ] = sbExtInversion Γ⊢γ◀a⇒Δ
    varExist Δ₂ B₂ Δ₂⊢B₂ Δ⊢drop1⇒Δ₂ Δ⊢id⇒Δ₂◁B₂ , steps = varTmInversion Δ⊢Var0∷A
    ⊢Δ≡Δ₂◁B₂ = idInversion Δ⊢id⇒Δ₂◁B₂
    ⊢Δ₁◁B₁≡Δ₂◁B₂ = ctxEqTrans (ctxEqSym ⊢Δ≡Δ₁◁B₁) ⊢Δ≡Δ₂◁B₂
    ⊢Δ₁≡Δ₂ , Δ₁⊢B₁≡B₂ = ctxEqExtInversion ⊢Δ₁◁B₁≡Δ₂◁B₂
    Γ⊢γ◀a⇒Δ₂◁B₂ = SbConv Γ⊢γ◀a⇒Δ ⊢Δ≡Δ₂◁B₂
    Δ₂◁B₂⊢drop⇒Δ₂ = display Δ₂⊢B₂
    open TyEqReason
    Γ⊢B₂[drop1][γ◀a]≡B₁[γ] =
      Γ ⊢begin-ty
        B₂ [ drop 1 ]ₑ [ γ ◀ a ]ₑ
      ty-≡⟨ tyEqSubstSubst Δ₂⊢B₂ Δ₂◁B₂⊢drop⇒Δ₂ Γ⊢γ◀a⇒Δ₂◁B₂ ⟩
        B₂ [ (drop 1) ∘ γ ◀ a ]ₑ
      ty-≡⟨ tyEqSubst₂ Δ₂⊢B₂ (SbComp Δ₂◁B₂⊢drop⇒Δ₂ Γ⊢γ◀a⇒Δ₂◁B₂) (SbEqDropExt Δ₂◁B₂⊢drop⇒Δ₂ Γ⊢γ◀a⇒Δ₂◁B₂) ⟩
        B₂ [ γ ]ₑ
      ty-≡⟨ tyEqSubst₁ Δ₁⊢B₁≡B₂ Γ⊢γ⇒Δ₁ ⟨∣
        B₁ [ γ ]ₑ
      ∎
    Γ⊢a∷A[γ◀a] = convertTm (substConversion Γ⊢γ◀a⇒Δ steps) (tmTyConv' Γ⊢a∷B₁[γ] Γ⊢B₂[drop1][γ◀a]≡B₁[γ])
  in TmSubst Δ⊢Var0∷A Γ⊢γ◀a⇒Δ , Γ⊢a∷A[γ◀a]
...| TmEqSubstVarDrop Δ⊢VarX∷A Γ⊢dropY⇒Δ = let
    Δ⊢A = tmWfTy Δ⊢VarX∷A
    Γ⊢VarX+Y∷A[dropY] = liftVar Δ⊢A Δ⊢VarX∷A Γ⊢dropY⇒Δ
  in TmSubst Δ⊢VarX∷A Γ⊢dropY⇒Δ , Γ⊢VarX+Y∷A[dropY]
...| TmEqLamSubst {Δ = Δ} {a = a} {A = A} {B = B} {Γ = Γ} {γ = γ} Δ⊢Lam-a∷PiAB Γ⊢γ⇒Δ = let
    lamInv C D Δ⊢C Δ◁C⊢D steps Δ◁C⊢a∷D = lamTmInversion Δ⊢Lam-a∷PiAB
    Γ⊢C[γ] = tySubst Δ⊢C Γ⊢γ⇒Δ
    Δ⊢PiCD = tyPi Δ⊢C Δ◁C⊢D
    Γ◁C[γ]⊢drop1⇒Γ = display Γ⊢C[γ]
    Γ◁C[γ]⊢liftγ⇒Δ◁C = liftSb Γ⊢γ⇒Δ Δ⊢C
    Γ◁C[γ]⊢a[liftγ]∷D[liftγ] = TmSubst Δ◁C⊢a∷D Γ◁C[γ]⊢liftγ⇒Δ◁C
    Γ⊢Lam-a[liftγ]∷PiC[γ][D[liftγ]] = TmLam Γ◁C[γ]⊢a[liftγ]∷D[liftγ]
    body = tmTyConv' Γ⊢Lam-a[liftγ]∷PiC[γ][D[liftγ]] (tyEqPiSubst Δ⊢PiCD Γ⊢γ⇒Δ)
  in TmSubst Δ⊢Lam-a∷PiAB Γ⊢γ⇒Δ , convertTm (substConversion Γ⊢γ⇒Δ steps) body
...| TmEqPiSubst p sb = let eq = tyEqUSubst sb
  in TmTyConv (TmSubst p sb) eq , TmTyConv (piSubstTyping p sb) eq
...| TmEqAppSubst {Δ = Δ} {f = f} {π = π} {a = a} {A = T} {Γ = Γ} {γ = γ} Δ⊢f∙a∷T Γ⊢γ⇒Δ = let
    appInv A B Δ⊢PiAB Δ⊢f∷PiAB Δ⊢a∷A steps = appTmInversion Δ⊢f∙a∷T
    Δ⊢A , Δ◁A⊢B = piTyInversion Δ⊢PiAB
    ⊢Δ = tyWfCtx Δ⊢A
    ⊢Γ = sbWfCtx Γ⊢γ⇒Δ
    Γ⊢A[γ] = tySubst Δ⊢A Γ⊢γ⇒Δ
    Γ⊢a[γ]∷A[γ] = TmSubst Δ⊢a∷A Γ⊢γ⇒Δ
    Δ⊢id◀a⇒Δ◁A = section Δ⊢A Δ⊢a∷A
    Γ⊢id◀a[γ]⇒Γ◁A[γ] = section Γ⊢A[γ] Γ⊢a[γ]∷A[γ]
    Γ◁A[γ]⊢liftγ⇒Δ◁A = liftSb Γ⊢γ⇒Δ Δ⊢A
    open TyEqReason
    -- Substitution acts on B in the opposite direction to the context
    -- maps in liftSectionCommute. Write s(t) for idₛ ◀ t.
    --
    --                B ─────────── [ s(a) ]ₑ ───────────→ B [ s(a) ]ₑ
    --                │                                         │
    --   [ liftAt A γ ]ₑ  ↓                                         ↓  [ γ ]ₑ
    --          B [ liftAt A γ ]ₑ ── [ s(a [ γ ]ₑ) ]ₑ ───→ B [ s(a) ]ₑ [ γ ]ₑ
    --
    -- TmApp gives the path down then right. The other path gives the
    -- type of the original application after γ, before replaying steps.
    Γ⊢liftγ∘id◀a[γ]≡id◀a∘γ⇒Δ◁A = liftSectionCommute Γ⊢γ⇒Δ Δ⊢A Δ⊢a∷A
    Γ⊢B[liftγ][id◀a]≡B[id◀a][γ] =
      Γ ⊢begin-ty
        B [ liftAt A γ ]ₑ [ idₛ ◀ a [ γ ]ₑ ]ₑ
      ty-≡⟨ tyEqSubstSubst Δ◁A⊢B Γ◁A[γ]⊢liftγ⇒Δ◁A Γ⊢id◀a[γ]⇒Γ◁A[γ] ⟩
        B [ liftAt A γ ∘ idₛ ◀ a [ γ ]ₑ ]ₑ
      ty-≡⟨ tyEqSubst₂ Δ◁A⊢B (SbComp Γ◁A[γ]⊢liftγ⇒Δ◁A Γ⊢id◀a[γ]⇒Γ◁A[γ]) Γ⊢liftγ∘id◀a[γ]≡id◀a∘γ⇒Δ◁A ⟩
        B [ idₛ ◀ a ∘ γ ]ₑ
      ty-≡⟨ tyEqSubstSubst Δ◁A⊢B Δ⊢id◀a⇒Δ◁A Γ⊢γ⇒Δ ⟨∣
        B [ idₛ ◀ a ]ₑ [ γ ]ₑ
      ∎

    Γ⊢f[γ]∙a[γ]∷T[γ] =
      begin
        intro-⟨ Δ⊢f∷PiAB ⟩  Δ ⊢ f ∷ Pi π A B
      ⎯⎯⎯⎯⟨ Tm-Subst-by Γ⊢γ⇒Δ ⟩
        Γ ⊢ f [ γ ]ₑ ∷ Pi π A B [ γ ]ₑ
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqPiSubst Δ⊢PiAB Γ⊢γ⇒Δ) ⟩
        Γ ⊢ f [ γ ]ₑ ∷ Pi π (A [ γ ]ₑ) (B [ liftAt A γ ]ₑ)
      ⎯⎯⎯⎯⟨ Tm-App-on  Γ⊢a[γ]∷A[γ] ⟩
        Γ ⊢ (f [ γ ]ₑ) ∙[ π ] (a [ γ ]ₑ) ∷ B [ liftAt A γ ]ₑ [ idₛ ◀ a [ γ ]ₑ ]ₑ
      ⎯⎯⎯⎯⟨ Tm-TyConv-by Γ⊢B[liftγ][id◀a]≡B[id◀a][γ] ⟩
        Γ ⊢ (f [ γ ]ₑ) ∙[ π ] (a [ γ ]ₑ) ∷ B [ idₛ ◀ a ]ₑ [ γ ]ₑ
      ⎯⎯⎯⎯⟨ convertTm (substConversion Γ⊢γ⇒Δ steps) ⟩
        Γ ⊢ (f [ γ ]ₑ) ∙[ π ] (a [ γ ]ₑ) ∷ T [ γ ]ₑ
      ∎
  in (TmSubst Δ⊢f∙a∷T Γ⊢γ⇒Δ) , Γ⊢f[γ]∙a[γ]∷T[γ]
...| TmEqSubstSubst Ξ⊢a∷A Δ⊢δ⇒Ξ Γ⊢γ⇒Δ = let
    Γ⊢A[δ][γ]≡A[δ∘γ] = tyEqSubstSubst (tmWfTy Ξ⊢a∷A) Δ⊢δ⇒Ξ Γ⊢γ⇒Δ
  in TmTyConv (TmSubst (TmSubst Ξ⊢a∷A Δ⊢δ⇒Ξ) Γ⊢γ⇒Δ) Γ⊢A[δ][γ]≡A[δ∘γ] ,
     TmSubst Ξ⊢a∷A (SbComp Δ⊢δ⇒Ξ Γ⊢γ⇒Δ)
...| TmEqUSubst Γ⊢γ⇒Δ = let
    ⊢Γ = sbWfCtx Γ⊢γ⇒Δ
    ⊢Δ = sbWfCodomain Γ⊢γ⇒Δ
    Γ⊢Ul∷USl[γ] = TmSubst (TmUniv ⊢Δ) Γ⊢γ⇒Δ
  in TmTyConv Γ⊢Ul∷USl[γ] (tyEqUSubst Γ⊢γ⇒Δ) , TmUniv ⊢Γ
...| TmEqPiBeta Γ⊢A Γ◁A⊢b∷B Γ⊢a∷A = let
    Γ⊢Lam-b∷PiAB = TmLam Γ◁A⊢b∷B
    Γ⊢id◀a⇒Γ◁A = section Γ⊢A Γ⊢a∷A
  in TmApp Γ⊢Lam-b∷PiAB Γ⊢a∷A , TmSubst Γ◁A⊢b∷B Γ⊢id◀a⇒Γ◁A
...| TmEqPiEta {Γ = Γ} {f = f} {π = π} {A = A} {B = B} Γ⊢f∷PiAB = let
    Γ⊢PiAB = tmWfTy Γ⊢f∷PiAB
    Γ⊢A , Γ◁A⊢B = piTyInversion Γ⊢PiAB
    ⊢Γ◁A = ctxExt Γ⊢A
    Γ◁A⊢drop1⇒Γ = display Γ⊢A
    Γ◁A⊢A[drop1] = tySubst Γ⊢A Γ◁A⊢drop1⇒Γ
    Γ◁A⊢var0∷A[drop1] = TmVarᶻ Γ⊢A
    Γ◁A⊢id◀var0⇒Γ◁A◁A[drop1] = section Γ◁A⊢A[drop1] Γ◁A⊢var0∷A[drop1]
    Γ◁A◁A[drop1]⊢lift[drop1]⇒Γ◁A = liftSb Γ◁A⊢drop1⇒Γ Γ⊢A
    open TyEqReason
    tyEq =
      Γ ◁ A ⊢begin-ty
        B [ liftAt A (drop 1) ]ₑ [ idₛ ◀ varAt A 0 ]ₑ
      ty-≡⟨ tyEqSubstSubst Γ◁A⊢B Γ◁A◁A[drop1]⊢lift[drop1]⇒Γ◁A Γ◁A⊢id◀var0⇒Γ◁A◁A[drop1] ⟩
        B [ liftAt A (drop 1) ∘ idₛ ◀ varAt A 0 ]ₑ
      ty-≡⟨ tyEqSubst₂ Γ◁A⊢B (SbComp Γ◁A◁A[drop1]⊢lift[drop1]⇒Γ◁A Γ◁A⊢id◀var0⇒Γ◁A◁A[drop1]) (liftDropEq Γ⊢A) ⟩
        B [ idₛ ]ₑ
      ty-≡⟨ tyEqSubstId Γ◁A⊢B ⟩∣
        B
      ∎

    Γ⊢Lam[f[drop1]∙Var0]∷PiAB =
      begin
        intro-⟨ Γ⊢f∷PiAB ⟩  Γ ⊢ f ∷ Pi π A B
      ⎯⎯⎯⎯⟨ Tm-Subst-by Γ◁A⊢drop1⇒Γ ⟩
        Γ ◁ A ⊢ f [ drop 1 ]ₑ ∷ Pi π A B [ drop 1 ]ₑ
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqPiSubst Γ⊢PiAB Γ◁A⊢drop1⇒Γ) ⟩
        Γ ◁ A ⊢ f [ drop 1 ]ₑ ∷ Pi π (A [ drop 1 ]ₑ) (B [ liftAt A (drop 1) ]ₑ)
      ⎯⎯⎯⎯⟨ Tm-App-on Γ◁A⊢var0∷A[drop1] ⟩
        Γ ◁ A ⊢ (f [ drop 1 ]ₑ) ∙[ π ] Var 0 ∷ B [ liftAt A (drop 1) ]ₑ [ idₛ ◀ varAt A 0 ]ₑ
      ⎯⎯⎯⎯⟨ Tm-TyConv-by tyEq ⟩
        Γ ◁ A ⊢ (f [ drop 1 ]ₑ) ∙[ π ] Var 0 ∷ B
      ⎯⎯⎯⎯⟨ Tm-Lam-abs Γ⊢A ⟩
        Γ ⊢ Lam π ((f [ drop 1 ]ₑ) ∙[ π ] Var 0) ∷ Pi π A B
      ∎
  in Γ⊢f∷PiAB , Γ⊢Lam[f[drop1]∙Var0]∷PiAB

-- sbEqWf : Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Γ ⊢ γ₁ ⇒ Δ × Γ ⊢ γ₂ ⇒ Δ
sbEqWf {Γ}{γ₁} {γ₂} {Δ} eq with eq
...| SbEqSym Γ⊢γ₂≡γ₁⇒Δ = swap (sbEqWf Γ⊢γ₂≡γ₁⇒Δ)
...| SbEqTrans Γ⊢γ₁≡γ₂⇒Δ Γ⊢γ₂≡γ₃⇒Δ  = proj₁₂ (sbEqWf Γ⊢γ₁≡γ₂⇒Δ) (sbEqWf Γ⊢γ₂≡γ₃⇒Δ)
...| SbEqExt Γ⊢γ₁≡γ₂⇒Δ Δ⊢A Γ⊢a≡b∷Aγ₁ = let
    Γ⊢γ₁⇒Δ , Γ⊢γ₂⇒Δ = sbEqWf Γ⊢γ₁≡γ₂⇒Δ
    Γ⊢Aγ₁≡Aγ₂ = tyEqSubst₂ Δ⊢A Γ⊢γ₁⇒Δ Γ⊢γ₁≡γ₂⇒Δ
    Γ⊢a∷Aγ₁ , Γ⊢b∷Aγ₁ = tmEqWf Γ⊢a≡b∷Aγ₁
    Γ⊢b∷Aγ₂ = TmTyConv Γ⊢b∷Aγ₁ Γ⊢Aγ₁≡Aγ₂
  in SbExt Γ⊢γ₁⇒Δ Δ⊢A Γ⊢a∷Aγ₁ , SbExt Γ⊢γ₂⇒Δ Δ⊢A Γ⊢b∷Aγ₂
...| SbEqComp Δ⊢δ₁≡δ₂⇒Ξ Γ⊢γ₁≡γ₂⇒Δ = let
    Δ⊢δ₁⇒Ξ , Δ⊢δ₂⇒Ξ = sbEqWf Δ⊢δ₁≡δ₂⇒Ξ
    Γ⊢γ₁⇒Δ , Γ⊢γ₂⇒Δ = sbEqWf Γ⊢γ₁≡γ₂⇒Δ
  in SbComp Δ⊢δ₁⇒Ξ Γ⊢γ₁⇒Δ , SbComp Δ⊢δ₂⇒Ξ Γ⊢γ₂⇒Δ
...| SbEqConv Γ⊢γ₁≡γ₂⇒Δ₁ ⊢Δ₁≡Δ₂ = let
    Γ⊢γ₁⇒Δ₁ , Γ⊢γ₂⇒Δ₁ = sbEqWf Γ⊢γ₁≡γ₂⇒Δ₁
  in SbConv Γ⊢γ₁⇒Δ₁ ⊢Δ₁≡Δ₂ , SbConv Γ⊢γ₂⇒Δ₁ ⊢Δ₁≡Δ₂
...| SbEqCompAssoc Ξ⊢ξ⇒Θ Δ⊢δ⇒Ξ Γ⊢γ⇒Δ = let
    Γ⊢ξ∘δ∘γ⇒Θ = SbComp (SbComp Ξ⊢ξ⇒Θ Δ⊢δ⇒Ξ) Γ⊢γ⇒Δ
    Γ⊢ξ∘[δ∘γ]⇒Θ = SbComp Ξ⊢ξ⇒Θ  (SbComp Δ⊢δ⇒Ξ Γ⊢γ⇒Δ)
  in Γ⊢ξ∘δ∘γ⇒Θ , Γ⊢ξ∘[δ∘γ]⇒Θ
...| SbEqIdₗ Δ⊢id⇒Ξ Γ⊢γ⇒Δ = let
    ⊢Δ≡Ξ = idInversion Δ⊢id⇒Ξ
    Γ⊢γ⇒Ξ = SbConv Γ⊢γ⇒Δ ⊢Δ≡Ξ
    Γ⊢id∘γ⇒Ξ = SbComp Δ⊢id⇒Ξ Γ⊢γ⇒Δ
  in Γ⊢id∘γ⇒Ξ , Γ⊢γ⇒Ξ
...| SbEqIdᵣ Δ⊢γ⇒Ξ Γ⊢id⇒Δ = let
    ⊢Γ≡Δ = idInversion Γ⊢id⇒Δ
    Γ⊢γ⇒Ξ = sbStability' ⊢Γ≡Δ Δ⊢γ⇒Ξ
    Γ⊢γ∘id⇒Ξ = SbComp Δ⊢γ⇒Ξ Γ⊢id⇒Δ
  in Γ⊢γ∘id⇒Ξ , Γ⊢γ⇒Ξ
...| SbEqExtVar {Γ = Γ} {A = A} Γ⊢Var0∷A = let
    varExist Γ' B Γ'⊢B Γ⊢drop1⇒Γ' Γ⊢id⇒Γ'◁B , _ = varTmInversion Γ⊢Var0∷A
    ⊢Γ = tmWfCtx Γ⊢Var0∷A
    ⊢Γ≡Γ'◁B = idInversion Γ⊢id⇒Γ'◁B
  in (
      begin
        intro-⟨ tmStability' ⊢Γ≡Γ'◁B (TmVarᶻ Γ'⊢B) ⟩ Γ ⊢ Var 0 ∷ B [ drop 1 ]ₑ
      ⎯⎯⎯⎯⟨ SbExt Γ⊢drop1⇒Γ' Γ'⊢B  ⟩
        Γ ⊢ drop 1 ◀ varAt A 0 ⇒ Γ' ◁ B
      ⎯⎯⎯⎯⟨ Sb-Conv-by' ⊢Γ≡Γ'◁B  ⟩
        Γ ⊢ drop 1 ◀ varAt A 0 ⇒ Γ
      ∎
    ) , (SbId ⊢Γ)
...| SbEqDropExt Δ⊢drop1⇒Ξ Γ⊢γ◀a⇒Δ = let
    Γ⊢drop1∘[γ◀a]⇒Ξ = SbComp Δ⊢drop1⇒Ξ Γ⊢γ◀a⇒Δ
    ctxExtInv _ _ Δ'⊢A ⊢Δ≡Δ'◁A , Γ⊢γ⇒Δ' , Γ⊢a∷Aγ = sbExtInversion Γ⊢γ◀a⇒Δ
    _ , ctxExtInv _ _ Δ''⊢A ⊢Δ≡Δ''◁A , ⊢Δ''≡Ξ = drop1Inversion Δ⊢drop1⇒Ξ
    ⊢Δ'◁A≡Δ''◁A = ctxEqTrans (ctxEqSym ⊢Δ≡Δ'◁A) ⊢Δ≡Δ''◁A
    ⊢Δ'≡Δ'' = ctxEqExtPrefix ⊢Δ'◁A≡Δ''◁A
    ⊢Δ'≡Ξ = ctxEqTrans ⊢Δ'≡Δ'' ⊢Δ''≡Ξ
    Γ⊢γ⇒Ξ = SbConv Γ⊢γ⇒Δ' ⊢Δ'≡Ξ
  in Γ⊢drop1∘[γ◀a]⇒Ξ , Γ⊢γ⇒Ξ
...| SbEqDropComp Δ⊢dropX⇒Ξ Γ⊢drop1⇒Δ = let
    Γ⊢dropX∘drop1⇒Ξ = SbComp Δ⊢dropX⇒Ξ Γ⊢drop1⇒Δ
    _ , ctxExtInv _ _ Γ'⊢A ⊢Γ≡Γ'◁A , ⊢Γ'≡Δ = drop1Inversion Γ⊢drop1⇒Δ
    Γ'⊢dropX⇒Ξ = sbStability' ⊢Γ'≡Δ Δ⊢dropX⇒Ξ
    Γ'◁A⊢dropSX⇒Ξ = SbDropˢ Γ'⊢dropX⇒Ξ Γ'⊢A
    Γ⊢dropSX⇒Ξ = sbStability' ⊢Γ≡Γ'◁A Γ'◁A⊢dropSX⇒Ξ
  in Γ⊢dropX∘drop1⇒Ξ , Γ⊢dropSX⇒Ξ
...| SbEqExtComp {Δ = Δ} {δ = δ} {a = a} {Ξ = Ξ} {Γ = Γ} {γ = γ} Δ⊢δ◀a⇒Ξ Γ⊢γ⇒Δ = let
    ctxExtInv Ξ₁ A Ξ₁⊢A ⊢Ξ≡Ξ₁◁A , Δ⊢δ⇒Ξ₁ , Δ⊢a∷Aδ = sbExtInversion Δ⊢δ◀a⇒Ξ
  in (SbComp Δ⊢δ◀a⇒Ξ Γ⊢γ⇒Δ) , (
      begin
        intro-⟨ Δ⊢a∷Aδ ⟩  Δ ⊢ a ∷ A [ δ ]ₑ
      ⎯⎯⎯⎯⟨ Tm-Subst-by Γ⊢γ⇒Δ ⟩
        Γ ⊢ a [ γ ]ₑ ∷ A [ δ ]ₑ [ γ ]ₑ
      ⎯⎯⎯⎯⟨ Tm-TyConv-by (tyEqSubstSubst Ξ₁⊢A Δ⊢δ⇒Ξ₁ Γ⊢γ⇒Δ) ⟩
        Γ ⊢ a [ γ ]ₑ ∷ A [ δ ∘ γ ]ₑ
      ⎯⎯⎯⎯⟨ Sb-Ext-to (SbComp Δ⊢δ⇒Ξ₁ Γ⊢γ⇒Δ) Ξ₁⊢A ⟩
        Γ ⊢ (δ ∘ γ) ◀ a [ γ ]ₑ  ⇒ Ξ₁ ◁ A
      ⎯⎯⎯⎯⟨ Sb-Conv-by' ⊢Ξ≡Ξ₁◁A ⟩
        Γ ⊢ (δ ∘ γ) ◀ a [ γ ]ₑ  ⇒ Ξ
      ∎
    )
