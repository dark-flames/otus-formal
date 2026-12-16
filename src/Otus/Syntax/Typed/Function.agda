{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Typed.Function where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Syntax.Typed.Base
open import Otus.Syntax.Typed.Properties
open import Otus.Syntax.Typed.Telescope

open Product

-- Derived notation, available under Syntax.Curried. Each argument
-- extends the telescope at the stage selected by π. These nonempty
-- forms unfold to unary Π, λ and application. Partial application
-- is ordinary application to the initial arguments.
module Functions {ι : Stage} {s : Sort} (π : Arrow ι s) where
  private
    variable
      Γ Δ Ξ : Context
      Θ Ω : Tele ι
      A B a b : Entry ι
      t f h X Y : Tm s
      xs ys : Rec ι
      γ δ : Substitution
      u v : Universe

  private
    arrows : Tele ι → Tm s → Tm s
    arrows εₜ X = X
    arrows (A ▷ Θ) X = Pi π A (arrows Θ X)

    abstractAll : Tele ι → Tm s → Tm s
    abstractAll εₜ b = b
    abstractAll (A ▷ Θ) b = Lam π (abstractAll Θ b)

    applyAll : Tm s → Rec ι → Tm s
    applyAll f εᵣ = f
    applyAll f (a ▹ xs) = applyAll (f ∙[ π ] a) xs

    expand : Tele ι → Tm s → Tm s
    expand εₜ f = f
    expand (A ▷ Θ) f = Lam π (expand Θ ((f [ drop 1 ]ₑ) ∙[ π ] Var 0))

  Piₙ : Entry ι → Tele ι → Tm s → Tm s
  Piₙ A Θ X = Pi π A (arrows Θ X)

  Lamₙ : Tele ι → Tm s → Tm s
  Lamₙ Θ b = Lam π (abstractAll Θ b)

  Appₙ : Tm s → Entry ι → Rec ι → Tm s
  Appₙ f a xs = applyAll (f ∙[ π ] a) xs

  private
    form : Γ ⊢ₜ Θ ∈ᵤ u → Γ ◁ₜ Θ ⊢ X ∈ᵤ u → Γ ⊢ arrows Θ X ∈ᵤ u
    form (TeleEmpty _) X = X
    form {u = u} (TeleCons A t) X = tyUnivConv (TmPi A (form t X)) (⊔ᵤ-idem u)

    formed : Γ ⊢ₜ Θ ∈ᵤ u → Γ ◁ₜ Θ ⊢ X → Γ ⊢ arrows Θ X
    formed (TeleEmpty _) X = X
    formed (TeleCons A t) X = tyPi (tyRussel A) (formed t X)

    abstractEq : Γ ⊢ₜ Θ ∈ᵤ u → Γ ◁ₜ Θ ⊢ f ≡ⱼ h ∷ X →
      Γ ⊢ abstractAll Θ f ≡ⱼ abstractAll Θ h ∷ arrows Θ X
    abstractEq (TeleEmpty _) b = b
    abstractEq (TeleCons _ t) b = TmEqLam (abstractEq t b)

    abstractTm : Γ ⊢ₜ Θ ∈ᵤ u → Γ ◁ₜ Θ ⊢ h ∷ X → Γ ⊢ abstractAll Θ h ∷ arrows Θ X
    abstractTm t b = proj₁ (tmEqWf (abstractEq t (tmEqRefl b)))

    applyEq : Δ ⊢ₜ Θ ∈ᵤ u → Δ ◁ₜ Θ ⊢ X → Γ ⊢ γ ⇒ Δ →
      Γ ⊢ f ≡ⱼ h ∷ arrows Θ X [ γ ]ₑ → FieldsEq Γ γ Θ xs ys →
      Γ ⊢ applyAll f xs ≡ⱼ applyAll h ys ∷ X [ γ ◀ᵣ xs ]ₑ
    applyEq (TeleEmpty _) X g e (feNil _) = e
    applyEq t@(TeleCons A tail) X g e (feCons a xs) = let
        D = tyRussel A
        x = proj₁ (tmEqWf a)
        view = tyEqPiSubst (formed t X) g
        app = TmEqApp (proj₂ (tyEqWf view)) (TmEqConv e view) a
        coe = instantiateFamily g D (formed tail X) x
      in applyEq tail X (SbExt g D x) (TmEqConv app coe) xs

  TmPiₙ : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ◁ₜ (A ▷ Θ) ⊢ X ∈ᵤ v → Γ ⊢ Piₙ A Θ X ∈ᵤ (u ⊔ᵤ v)
  TmPiₙ t X = form (teleCum t u₁⊆u₁⊔u₂) (liftTy X u₂⊆u₁⊔u₂)

  TmEqLamₙ : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ◁ₜ (A ▷ Θ) ⊢ f ≡ⱼ h ∷ X →
    Γ ⊢ Lamₙ Θ f ≡ⱼ Lamₙ Θ h ∷ Piₙ A Θ X
  TmEqLamₙ = abstractEq

  TmLamₙ : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ◁ₜ (A ▷ Θ) ⊢ h ∷ X →
    Γ ⊢ Lamₙ Θ h ∷ Piₙ A Θ X
  TmLamₙ = abstractTm

  TmEqAppₙ : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ◁ₜ (A ▷ Θ) ⊢ X →
    Γ ⊢ f ≡ⱼ h ∷ Piₙ A Θ X → FieldsEq Γ idₛ (A ▷ Θ) (a ▹ xs) (b ▹ ys) →
    Γ ⊢ Appₙ f a xs ≡ⱼ Appₙ h b ys ∷ X [ idₛ ◀ᵣ (a ▹ xs) ]ₑ
  TmEqAppₙ t X e args = applyEq t X (SbId (teleCtx t)) (tmEqConv' e (tyEqSubstId (formed t X))) args

  TmAppₙ : Γ ◁ₜ (A ▷ Θ) ⊢ X → Γ ⊢ f ∷ Piₙ A Θ X → Γ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) →
    Γ ⊢ Appₙ f a xs ∷ X [ idₛ ◀ᵣ (a ▹ xs) ]ₑ
  TmAppₙ X f (recAt t args) = proj₁ (tmEqWf (TmEqAppₙ t X (tmEqRefl f) (fieldsRefl args)))

  private
    applyBeta : Δ ⊢ₜ Θ ∈ᵤ u → Δ ◁ₜ Θ ⊢ t ∷ X → Γ ⊢ γ ⇒ Δ →
      Γ ⊢ f ≡ⱼ abstractAll Θ t [ γ ]ₑ ∷ arrows Θ X [ γ ]ₑ → Fields Γ γ Θ xs →
      Γ ⊢ applyAll f xs ≡ⱼ t [ γ ◀ᵣ xs ]ₑ ∷ X [ γ ◀ᵣ xs ]ₑ
    applyBeta (TeleEmpty _) _ _ e (nil _) = e
    applyBeta t@(TeleCons A tail) b g e (cons a xs) = let
        D = tyRussel A
        C = formed tail (tmWfTy b)
        k = abstractTm tail b
        l = liftSb g D
        sec = section (tySubst D g) a
        view = tyEqPiSubst (tyPi {π = π} D C) g
        fn = TmEqConv (TmEqTrans e (TmEqLamSubst (TmLam {π = π} k) g)) view
        app = TmEqApp (proj₂ (tyEqWf view)) fn (tmEqRefl a)
        beta = TmEqPiBeta {π = π} (tySubst D g) (TmSubst k l) a
        start = TmEqConv (TmEqTrans app beta) (instantiateFamily g D C a)
        square = instantiateLift g D a
        push = TmEqTrans (TmEqSubstSubst k l sec) (tmEqSubst₂ k square)
        step′ = TmEqTrans start (TmEqConv push (tyEqSubst₂ C (SbComp l sec) square))
      in applyBeta tail b (SbExt g D a) step′ xs

    expandEta : Γ ⊢ₜ Θ ∈ᵤ u → Γ ◁ₜ Θ ⊢ X → Γ ⊢ f ∷ arrows Θ X →
      Γ ⊢ f ≡ⱼ expand Θ f ∷ arrows Θ X
    expandEta (TeleEmpty _) X f = tmEqRefl f
    expandEta (TeleCons A t) X f = let
        D = tyRussel A
        C = formed t X
        d = display D
        a = TmVarᶻ D
        fn = TmTyConv (TmSubst f d) (tyEqPiSubst (tyPi {π = π} D C) d)
        coe = tyEqTrans (instantiateFamily d D C a)
                (tyEqTrans (tyEqSubst₂ C (SbExt d D a) (SbEqExtVar a)) (tyEqSubstId C))
        app = TmTyConv (TmApp fn a) coe
      in TmEqTrans (TmEqPiEta f) (TmEqLam (expandEta t X app))

  PiₙBeta : Γ ◁ₜ (A ▷ Θ) ⊢ h ∷ X → Γ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) →
    Γ ⊢ Appₙ (Lamₙ Θ h) a xs ≡ⱼ h [ idₛ ◀ᵣ (a ▹ xs) ]ₑ ∷ X [ idₛ ◀ᵣ (a ▹ xs) ]ₑ
  PiₙBeta b (recAt t args) = let
      fn = abstractTm t b
      e = tmEqConv' (TmEqSym (TmEqSubstId fn)) (tyEqSubstId (tmWfTy fn))
    in applyBeta t b (SbId (teleCtx t)) e args

  Expandₙ : Entry ι → Tele ι → Tm s → Tm s
  Expandₙ A Θ f = expand (A ▷ Θ) f

  PiₙEta : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ◁ₜ (A ▷ Θ) ⊢ X → Γ ⊢ f ∷ Piₙ A Θ X →
    Γ ⊢ f ≡ⱼ Expandₙ A Θ f ∷ Piₙ A Θ X
  PiₙEta = expandEta

  private
    arrowsCong : TeleEq Γ Θ Ω → Γ ◁ₜ Θ ⊢ X ≡ⱼ Y → Γ ⊢ arrows Θ X ≡ⱼ arrows Ω Y
    arrowsCong (teEmpty _) e = e
    arrowsCong (teCons d t) e = tyEqPi (proj₁ (tyEqWf d)) d (arrowsCong t e)

    arrowsSub : Δ ⊢ₜ Θ ∈ᵤ u → Δ ◁ₜ Θ ⊢ X → Γ ⊢ γ ⇒ Δ →
      Γ ⊢ arrows Θ X [ γ ]ₑ ≡ⱼ arrows (Θ [ γ ]ₜ) (X [ liftₜ Θ γ ]ₑ)
    arrowsSub (TeleEmpty _) X g = tyEqRefl (tySubst X g)
    arrowsSub t@(TeleCons A tail) X g = let
        D = tyRussel A
        rest = arrowsSub tail X (liftSb g D)
      in tyEqTrans (tyEqPiSubst (formed t X) g) (tyEqPi₂ (tySubst D g) rest)

    abstractSub : Δ ⊢ₜ Θ ∈ᵤ u → Δ ◁ₜ Θ ⊢ h ∷ X → Γ ⊢ γ ⇒ Δ →
      Γ ⊢ abstractAll Θ h [ γ ]ₑ ≡ⱼ abstractAll (Θ [ γ ]ₜ) (h [ liftₜ Θ γ ]ₑ) ∷ arrows Θ X [ γ ]ₑ
    abstractSub (TeleEmpty _) b g = tmEqRefl (TmSubst b g)
    abstractSub t@(TeleCons A tail) b g = let
        rest = abstractSub tail b (liftSb g (tyRussel A))
        view = tyEqPiSubst (formed t (tmWfTy b)) g
      in TmEqTrans (TmEqLamSubst (abstractTm t b) g) (tmEqConv' (TmEqLam rest) view)

    applySub : Ξ ⊢ₜ Θ ∈ᵤ u → Ξ ◁ₜ Θ ⊢ X → Δ ⊢ δ ⇒ Ξ →
      Δ ⊢ f ∷ arrows Θ X [ δ ]ₑ → Fields Δ δ Θ xs → Γ ⊢ γ ⇒ Δ →
      Γ ⊢ f [ γ ]ₑ ≡ⱼ h ∷ arrows Θ X [ δ ]ₑ [ γ ]ₑ →
      Γ ⊢ applyAll f xs [ γ ]ₑ ≡ⱼ applyAll h (xs [ γ ]ᵣ) ∷ X [ δ ◀ᵣ xs ]ₑ [ γ ]ₑ
    applySub (TeleEmpty _) X d f (nil _) g e = e
    applySub t@(TeleCons A tail) X d f (cons a xs) g e = let
        D = tyRussel A
        C = formed tail X
        D′ = tySubst D d
        C′ = tySubst C (liftSb d D)
        view = tyEqPiSubst (formed t X) d
        app = TmApp (TmTyConv f view) a
        conv = instantiateFamily d D C a
        view′ = tyEqPiSubst (tyPi {π = π} D′ C′) g
        fn = TmEqConv (TmEqConv e (tyEqSubst₁ view g)) view′
        step′ = TmEqApp (proj₂ (tyEqWf view′)) fn (tmEqRefl (TmSubst a g))
        push = TmEqTrans (TmEqAppSubst app g) (TmEqConv step′ (fiberSubst g D′ C′ a))
      in applySub tail X (SbExt d D a) (TmTyConv app conv) xs g (TmEqConv push (tyEqSubst₁ conv g))

  tyEqPiₙ : TeleEq Γ (A ▷ Θ) (B ▷ Ω) → Γ ◁ₜ (A ▷ Θ) ⊢ X ≡ⱼ Y →
    Γ ⊢ Piₙ A Θ X ≡ⱼ Piₙ B Ω Y
  tyEqPiₙ = arrowsCong

  tyEqPiₙSubst : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Δ ◁ₜ (A ▷ Θ) ⊢ X → Γ ⊢ γ ⇒ Δ →
    Γ ⊢ Piₙ A Θ X [ γ ]ₑ ≡ⱼ Piₙ (A [ γ ]ₑ) (Θ [ lift ι γ ]ₜ) (X [ liftₜ (A ▷ Θ) γ ]ₑ)
  tyEqPiₙSubst = arrowsSub

  TmEqLamₙSubst : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Δ ◁ₜ (A ▷ Θ) ⊢ h ∷ X → Γ ⊢ γ ⇒ Δ →
    Γ ⊢ Lamₙ Θ h [ γ ]ₑ ≡ⱼ Lamₙ (Θ [ lift ι γ ]ₜ) (h [ liftₜ (A ▷ Θ) γ ]ₑ) ∷ Piₙ A Θ X [ γ ]ₑ
  TmEqLamₙSubst = abstractSub

  TmEqAppₙSubst : Δ ◁ₜ (A ▷ Θ) ⊢ X → Δ ⊢ f ∷ Piₙ A Θ X →
    Δ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) → Γ ⊢ γ ⇒ Δ →
    Γ ⊢ Appₙ f a xs [ γ ]ₑ ≡ⱼ Appₙ (f [ γ ]ₑ) (a [ γ ]ₑ) (xs [ γ ]ᵣ)
      ∷ X [ idₛ ◀ᵣ (a ▹ xs) ]ₑ [ γ ]ₑ
  TmEqAppₙSubst X f (recAt t xs) g = let
      fn = tmTyConv' f (tyEqSubstId (formed t X))
    in applySub t X (SbId (teleCtx t)) fn xs g (tmEqRefl (TmSubst fn g))

open Functions object public renaming
  ( Piₙ to ObjPi
  ; Lamₙ to OLam
  ; Appₙ to OApp
  ; TmPiₙ to TmObjPi
  ; TmEqLamₙ to TmEqOLam
  ; TmLamₙ to TmOLam
  ; TmEqAppₙ to TmEqOApp
  ; TmAppₙ to TmOApp
  ; PiₙBeta to ObjPiBeta
  ; Expandₙ to OExpand
  ; PiₙEta to ObjPiEta
  ; tyEqPiₙ to tyEqObjPi
  ; tyEqPiₙSubst to tyEqObjPiSubst
  ; TmEqLamₙSubst to TmEqOLamSubst
  ; TmEqAppₙSubst to TmEqOAppSubst
  )

open Functions meta public renaming
  ( Piₙ to ValPi
  ; Lamₙ to ValLam
  ; Appₙ to ValApp
  ; TmPiₙ to TmValPi
  ; TmEqLamₙ to TmEqValLam
  ; TmLamₙ to TmValLam
  ; TmEqAppₙ to TmEqValApp
  ; TmAppₙ to TmValApp
  ; PiₙBeta to ValPiBeta
  ; Expandₙ to ValExpand
  ; PiₙEta to ValPiEta
  ; tyEqPiₙ to tyEqValPi
  ; tyEqPiₙSubst to tyEqValPiSubst
  ; TmEqLamₙSubst to TmEqValLamSubst
  ; TmEqAppₙSubst to TmEqValAppSubst
  )
