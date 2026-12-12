{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Identity where

open import Otus.Utils
open Product
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Presupposition
open import Otus.TwoLevel.Syntax.Typed.Properties.Utils

private
  variable
    Γ Δ : Context
    A B a a′ b b′ p q P Q d : Obj
    i j : Universe
    γ : Substitution

tyPaths : Γ ⊢ A ∈ᵤ i → Γ ⊢ a ∷ A → Γ ◁ A ⊢ paths A a ∈ᵤ i
tyPaths A a = let
    drop₁ = display (tyRussel A)
    A↑ = TmTyConv (TmSubst A drop₁) (tyEqUSubst drop₁)
  in TmId A↑ (TmSubst a drop₁) (TmVarᶻ (tyRussel A))

tyMotiveBody : Γ ⊢ A ∈ᵤ i → Γ ⊢ a ∷ A → Γ ◁ A ⊢ Pi object (paths A a) (Univ j)
tyMotiveBody A a = let I = tyRussel (tyPaths A a) in tyPi I (tyUniv (ctxExt I))

tyMotive : Γ ⊢ A ∈ᵤ i → Γ ⊢ a ∷ A → Γ ⊢ Motive A a j
tyMotive A a = tyPi (tyRussel A) (tyMotiveBody A a)

tyEqMotive : Γ ⊢ A ∈ᵤ i → Γ ⊢ a ∷ A → Γ ⊢ A ≡ⱼ B ∈ᵤ i → Γ ⊢ a ≡ⱼ a′ ∷ A →
  Γ ⊢ Motive A a j ≡ⱼ Motive B a′ j
tyEqMotive A a A≡B a≡a′ = let
    drop₁ = display (tyRussel A)
    I = tyRussel (tyPaths A a)
    eq = TmEqId (TmEqConv (tmEqSubst₁ A≡B drop₁) (tyEqUSubst drop₁))
           (tmEqSubst₁ a≡a′ drop₁) (tmEqRefl (TmVarᶻ (tyRussel A)))
  in tyEqPi (tyRussel A) (tyEqRussel A≡B) (tyEqPi₁ I (tyEqRussel eq) (tyUniv (ctxExt I)))

private
  -- Cutting the last variable turns the generic paths into paths to b.
  -- Both a section and a lifted substitution have this form.
  pathsExt : Δ ⊢ A ∈ᵤ i → Δ ⊢ a ∷ A → Γ ⊢ γ ◀ b ⇒ Δ ◁ A →
    Γ ⊢ paths A a [ γ ◀ b ]ₑ ≡ⱼ Id (A [ γ ]ₑ) (a [ γ ]ₑ) b
  pathsExt A a ext = let
      D = tyRussel A
      drop₁ = display D
      elim = SbEqDropExt drop₁ ext
      comp = SbComp drop₁ ext
      A↑ = TmTyConv (TmSubst A drop₁) (tyEqUSubst drop₁)
      push = TmEqIdSubst A↑ (TmSubst a drop₁) (TmVarᶻ D) ext
      eqA = tyEqTrans (tyEqSubstSubst D drop₁ ext) (tyEqSubst₂ D comp elim)
      eqa = tmEqConv' (TmEqTrans (TmEqSubstSubst a drop₁ ext) (tmEqSubst₂ a elim))
               (tyEqSubstSubst D drop₁ ext)
      eqb = TmEqSubstVarExt (TmVarᶻ D) ext
      tyEqJdg _ eq = eqA
    in tyEqTrans (tyEqRussel push) (tyEqRussel (TmEqId eq eqa eqb))

  substBody : Δ ⊢ A ∈ᵤ i → Δ ⊢ a ∷ A → Γ ⊢ γ ⇒ Δ ◁ A →
    Γ ⊢ paths A a [ γ ]ₑ ≡ⱼ B →
    Γ ⊢ Pi object (paths A a) (Univ j) [ γ ]ₑ ≡ⱼ Pi object B (Univ j)
  substBody A a g eq = let
      I = tyRussel (tyPaths A a)
      push = tyEqPiSubst (tyMotiveBody A a) g
      body = tyEqPi (tySubst I g) eq (tyEqUSubst (liftSb g I))
    in tyEqTrans push body

-- The first application of P specializes the second binder to Id A a b.
motiveAt : Γ ⊢ A ∈ᵤ i → Γ ⊢ a ∷ A → Γ ⊢ b ∷ A →
  Γ ⊢ Pi object (paths A a) (Univ j) [ idₛ ◀ b ]ₑ ≡ⱼ Pi object (Id A a b) (Univ j)
motiveAt A a b = let
    D = tyRussel A
    s = section D b
    removeId = TmEqId (TmEqSubstId A) (tmEqConv' (TmEqSubstId a) (tyEqSubstId D))
                      (tmEqConv' (tmEqRefl b) (tyEqSubstId D))
  in substBody A a s (tyEqTrans (pathsExt A a s) (tyEqRussel removeId))

motiveSubst : Δ ⊢ A ∈ᵤ i → Δ ⊢ a ∷ A → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Motive A a j [ γ ]ₑ ≡ⱼ Motive (A [ γ ]ₑ) (a [ γ ]ₑ) j
motiveSubst A a g = let
    D = tyRussel A
    Dγ = tySubst D g
    drop₁ = display Dγ
    up = liftSb g D
    eqA = tyEqSubstSubst D g drop₁
    tyEqJdg _ carrier = eqA
    eqa = tmEqConv' (TmEqSubstSubst a g drop₁) eqA
    align = TmEqId carrier eqa (tmEqRefl (TmVarᶻ Dγ))
    eq = tyEqTrans (pathsExt A a up) (tyEqSym (tyEqRussel align))
    body = substBody A a up eq
  in tyEqTrans (tyEqPiSubst (tyMotive A a) g) (tyEqPi₂ Dγ body)

motiveApp : Γ ⊢ A ∈ᵤ i → Γ ⊢ a ∷ A → Γ ⊢ b ∷ A → Γ ⊢ P ∷ Motive A a j →
  Γ ⊢ P ∙[ object ] b ∷ Pi object (Id A a b) (Univ j)
motiveApp A a b P = TmTyConv (TmApp P b) (motiveAt A a b)

motiveResult : Γ ⊢ A ∈ᵤ i → Γ ⊢ a ∷ A → Γ ⊢ b ∷ A → Γ ⊢ P ∷ Motive A a j →
  Γ ⊢ p ∷ Id A a b → Γ ⊢ P ∙[ object ] b ∙[ object ] p ∈ᵤ j
motiveResult A a b P p =
  TmTyConv (TmApp (motiveApp A a b P) p) (tyEqUSubst (section (tyRussel (TmId A a b)) p))

motiveResultEq : Γ ⊢ A ∈ᵤ i → Γ ⊢ a ∷ A → Γ ⊢ b ∷ A → Γ ⊢ p ∷ Id A a b →
  Γ ⊢ P ≡ⱼ Q ∷ Motive A a j → Γ ⊢ b ≡ⱼ b′ ∷ A → Γ ⊢ p ≡ⱼ q ∷ Id A a b →
  Γ ⊢ P ∙[ object ] b ∙[ object ] p ≡ⱼ Q ∙[ object ] b′ ∙[ object ] q ∈ᵤ j
motiveResultEq A a b p P≡Q b≡b′ p≡q = let
    I = tyRussel (TmId A a b)
    fn = TmEqConv (TmEqApp (tyMotive A a) P≡Q b≡b′) (motiveAt A a b)
    eq = TmEqApp (tyPi I (tyUniv (ctxExt I))) fn p≡q
  in TmEqConv eq (tyEqUSubst (section I p))

motiveResultSubst : Δ ⊢ A ∈ᵤ i → Δ ⊢ a ∷ A → Δ ⊢ b ∷ A → Δ ⊢ P ∷ Motive A a j →
  Δ ⊢ p ∷ Id A a b → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ (P ∙[ object ] b ∙[ object ] p) [ γ ]ₑ ≡ⱼ (P [ γ ]ₑ) ∙[ object ] (b [ γ ]ₑ) ∙[ object ] (p [ γ ]ₑ) ∈ᵤ j
motiveResultSubst A a b P p g = let
    I = tyRussel (TmId A a b)
    Iγ = tySubst I g
    fn = motiveApp A a b P
    -- Move the outer substitution through both applications.
    push = TmEqConv (TmEqAppSubst (motiveResult A a b P p) g) (tyEqUSubst g)
    view = tyEqTrans (tyEqPiSubst (tyPi I (tyUniv (ctxExt I))) g)
                     (tyEqPi₂ Iγ (tyEqUSubst (liftSb g I)))
    fnEq = TmEqConv (TmEqAppSubst fn g) view
    step = TmEqApp (tyPi Iγ (tyUniv (ctxExt Iγ))) fnEq (tmEqRefl (TmSubst p g))
  in TmEqTrans push (TmEqConv step (tyEqUSubst (section Iγ (TmSubst p g))))

motiveBaseSubst : Δ ⊢ A ∈ᵤ i → Δ ⊢ a ∷ A → Δ ⊢ P ∷ Motive A a j → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ (P ∙[ object ] a ∙[ object ] Refl) [ γ ]ₑ ≡ⱼ (P [ γ ]ₑ) ∙[ object ] (a [ γ ]ₑ) ∙[ object ] Refl ∈ᵤ j
motiveBaseSubst A a P g = let
    Aγ = TmTyConv (TmSubst A g) (tyEqUSubst g)
    aγ = TmSubst a g
    Pγ = TmTyConv (TmSubst P g) (motiveSubst A a g)
    eq = TmEqConv (TmEqReflSubst a g) (tyEqRussel (TmEqIdSubst A a a g))
    base = motiveResultSubst A a a P (TmRefl a) g
    reduce = motiveResultEq Aγ aγ aγ (TmRefl aγ) (tmEqRefl Pγ) (tmEqRefl aγ) (TmEqSym eq)
  in TmEqTrans base (TmEqSym reduce)

-- Expose all substituted premises. Neutral readback needs the same
-- conversions as regularity of the J substitution equation.
jSubstArgs : Δ ⊢ A ∈ᵤ i → Δ ⊢ a ∷ A → Δ ⊢ b ∷ A → Δ ⊢ P ∷ Motive A a j →
  Δ ⊢ d ∷ P ∙[ object ] a ∙[ object ] Refl → Δ ⊢ p ∷ Id A a b → Γ ⊢ γ ⇒ Δ →
  (Γ ⊢ A [ γ ]ₑ ∈ᵤ i) × (Γ ⊢ a [ γ ]ₑ ∷ A [ γ ]ₑ) × (Γ ⊢ b [ γ ]ₑ ∷ A [ γ ]ₑ) ×
  (Γ ⊢ P [ γ ]ₑ ∷ Motive (A [ γ ]ₑ) (a [ γ ]ₑ) j) ×
  (Γ ⊢ d [ γ ]ₑ ∷ (P [ γ ]ₑ) ∙[ object ] (a [ γ ]ₑ) ∙[ object ] Refl) ×
  (Γ ⊢ p [ γ ]ₑ ∷ Id (A [ γ ]ₑ) (a [ γ ]ₑ) (b [ γ ]ₑ))
jSubstArgs A a b P d p g = let
    Aγ = TmTyConv (TmSubst A g) (tyEqUSubst g)
    aγ = TmSubst a g
    Pγ = TmTyConv (TmSubst P g) (motiveSubst A a g)
    pγ = TmTyConv (TmSubst p g) (tyEqRussel (TmEqIdSubst A a b g))
    dγ = TmTyConv (TmSubst d g) (tyEqRussel (motiveBaseSubst A a P g))
  in Aγ , aγ , TmSubst b g , Pγ , dγ , pγ
