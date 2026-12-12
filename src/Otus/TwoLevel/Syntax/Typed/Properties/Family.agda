{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Family where

-- Syntactic substitution squares shared by telescopes and gluing.
open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties.Presupposition
open import Otus.TwoLevel.Syntax.Typed.Properties.Utils
open import Otus.TwoLevel.Syntax.Typed.Properties.Core
open import Otus.TwoLevel.Syntax.Typed.Properties.Subst
open import Otus.TwoLevel.Syntax.Typed.Properties.Heter
import Otus.TwoLevel.Syntax.Typed.Properties.Reason as Reason

private
  variable
    Γ Δ Ξ : Context
    δ σ : Substitution
    A B a : Tm _

sectionComp : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Γ ⊢ a ∷ A → Δ ⊢ (idₛ ◀ a) ∘ σ ≡ⱼ σ ◀ a [ σ ]ₑ ⇒ Γ ◁ A
sectionComp s A a = let
    id = SbId (tyWfCtx A)
    tails = SbEqIdₗ id s
    arg = tmTyConv' (TmSubst a s) (tyEqSubst₂ A (SbComp id s) tails)
  in SbEqTrans (SbEqExtComp (section A a) s) (sbEqExt₁ tails A arg)

liftPair : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Ξ ⊢ δ ⇒ Δ → Ξ ⊢ a ∷ A [ σ ]ₑ [ δ ]ₑ →
  Ξ ⊢ liftAt A σ ∘ δ ◀ a ≡ⱼ (σ ∘ δ) ◀ a ⇒ Γ ◁ A
liftPair s A d a = let
    As = tySubst A s
    ext = SbExt d As a
    wk = display As
    tails = SbEqTrans (SbEqCompAssoc s wk ext) (sbEqComp₂ s (SbEqDropExt wk ext))
    arg = TmEqConv (TmEqSubstVarExt (TmVarᶻ As) ext) (tyEq3Sb A s wk ext)
  in SbEqTrans (SbEqExtComp (liftSb s A) ext) (SbEqExt tails A arg)

familySubst : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Γ ◁ A ⊢ B → Ξ ⊢ δ ⇒ Δ → Ξ ⊢ a ∷ A [ σ ]ₑ [ δ ]ₑ →
  Ξ ⊢ B [ liftAt A σ ]ₑ [ δ ◀ a ]ₑ ≡ⱼ B [ (σ ∘ δ) ◀ a ]ₑ
familySubst {σ = σ} {A = A} {B = B} {Ξ = Ξ} {δ = δ} {a = a} Δ⊢σ⇒Γ Γ⊢A Γ◁A⊢B Ξ⊢δ⇒Δ Ξ⊢a∷Aσδ = let
    open Reason.TyEqReason
    liftσ = liftSb Δ⊢σ⇒Γ Γ⊢A
    δ◀a = SbExt Ξ⊢δ⇒Δ (tySubst Γ⊢A Δ⊢σ⇒Γ) Ξ⊢a∷Aσδ
    liftσ∘δ◀a≡σ∘δ◀a = liftPair Δ⊢σ⇒Γ Γ⊢A Ξ⊢δ⇒Δ Ξ⊢a∷Aσδ
  in Ξ ⊢begin-ty
       B [ liftAt A σ ]ₑ [ δ ◀ a ]ₑ
     ty-≡⟨ tyEqSubstSubst Γ◁A⊢B liftσ δ◀a ⟩
       B [ liftAt A σ ∘ (δ ◀ a) ]ₑ
     ty-≡⟨ tyEqSubst₂ Γ◁A⊢B (SbComp liftσ δ◀a) liftσ∘δ◀a≡σ∘δ◀a ⟩∣
       B [ (σ ∘ δ) ◀ a ]ₑ ∎

sectionSubst : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ a ∷ A →
  Δ ⊢ B [ idₛ ◀ a ]ₑ [ σ ]ₑ ≡ⱼ B [ σ ◀ a [ σ ]ₑ ]ₑ
sectionSubst {Δ} {σ} {A = A} {B = B} {a = a} Δ⊢σ⇒Γ Γ⊢A Γ◁A⊢B Γ⊢a∷A = let
    open Reason.TyEqReason
    Γ⊢id◀a⇒Γ◁A = section Γ⊢A Γ⊢a∷A
    Δ⊢section∘σ = SbComp Γ⊢id◀a⇒Γ◁A Δ⊢σ⇒Γ
  in Δ ⊢begin-ty
       B [ idₛ ◀ a ]ₑ [ σ ]ₑ
     ty-≡⟨ tyEqSubstSubst Γ◁A⊢B Γ⊢id◀a⇒Γ◁A Δ⊢σ⇒Γ ⟩
       B [ (idₛ ◀ a) ∘ σ ]ₑ
     ty-≡⟨ tyEqSubst₂ Γ◁A⊢B Δ⊢section∘σ (sectionComp Δ⊢σ⇒Γ Γ⊢A Γ⊢a∷A) ⟩∣
       B [ σ ◀ a [ σ ]ₑ ]ₑ ∎

instantiateLift : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Δ ⊢ a ∷ A [ σ ]ₑ → Δ ⊢ liftAt A σ ∘ idₛ ◀ a ≡ⱼ σ ◀ a ⇒ Γ ◁ A
instantiateLift s A a = let
    As = tySubst A s
    id = SbId (tmWfCtx a)
    ai = tmTyConv' a (tyEqSubstId As)
    tails = SbEqIdᵣ s id
    arg = tmTyConv' a (tyEqSubst₂ A (SbComp s id) tails)
  in SbEqTrans (liftPair s A id ai) (sbEqExt₁ tails A arg)

instantiateFamily : Δ ⊢ σ ⇒ Γ → Γ ⊢ A → Γ ◁ A ⊢ B → Δ ⊢ a ∷ A [ σ ]ₑ →
  Δ ⊢ B [ liftAt A σ ]ₑ [ idₛ ◀ a ]ₑ ≡ⱼ B [ σ ◀ a ]ₑ
instantiateFamily {Δ} {σ} {A = A} {B = B} {a = a} Δ⊢σ⇒Γ Γ⊢A Γ◁A⊢B Δ⊢a∷Aσ = let
    open Reason.TyEqReason
    liftσ = liftSb Δ⊢σ⇒Γ Γ⊢A
    Δ⊢id◀a⇒Δ◁Aσ = section (tySubst Γ⊢A Δ⊢σ⇒Γ) Δ⊢a∷Aσ
    Δ⊢liftσ∘section = SbComp liftσ Δ⊢id◀a⇒Δ◁Aσ
  in Δ ⊢begin-ty
       B [ liftAt A σ ]ₑ [ idₛ ◀ a ]ₑ
     ty-≡⟨ tyEqSubstSubst Γ◁A⊢B liftσ Δ⊢id◀a⇒Δ◁Aσ ⟩
       B [ liftAt A σ ∘ (idₛ ◀ a) ]ₑ
     ty-≡⟨ tyEqSubst₂ Γ◁A⊢B Δ⊢liftσ∘section (instantiateLift Δ⊢σ⇒Γ Γ⊢A Δ⊢a∷Aσ) ⟩∣
       B [ σ ◀ a ]ₑ ∎
