{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Rules.Pi where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation
open import Otus.TwoLevel.Semantics.Completeness.Validity
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Completeness.Rules.Subst

open Product
open PropositionalEq
open Related

private
  variable
    π : Arrow _ _
    Γ : Context
    A A′ B B′ a b c f g : Tm _
    u v : Universe
    ρ θ : Env

-- Expose a function code without assuming K for the stage index
-- shared by the two domains. Only this inversion splits the signature.
data PiView {u : Universe} {ι s} {π : Arrow ι s} {T R : Bound ι} {E F : Closure s}
    : PERUniv u (VPi π T E) (VPi π R F) → Set where
  piCode : (dom : PERUniv u T R)
    (cod : ∀ {v w} → At.El u dom v w →
      Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ F ⟧⇐ [ w ]ₐ ⇝_) (PERUniv u)) →
    PiView (Layer.PERUnivPi dom cod)

viewPi : ∀ {u ι s} {π : Arrow ι s} {T R E F}
  (p : PERUniv u (VPi π T E) (VPi π R F)) → PiView p
viewPi {π = object} (Layer.PERUnivPi dom cod) = piCode dom cod
viewPi {π = computation} (Layer.PERUnivPi dom cod) = piCode dom cod

applyLam : ∀ {ι s} {π : Arrow ι s} {E v} {w : Bound ι} →
  App⟨ VLam π E ∣ w ⟩⇝ v → ⟦ E ⟧⇐ [ w ]ₐ ⇝ v
applyLam {π = object} (EAppBeta h) = h
applyLam {π = computation} (EAppBeta h) = h

introPi : (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ] A ≡ A′) →
  (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ (Γ ◁ A) → ρ ∣ θ ⊨[ v ] B ≡ B′) →
  ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ⊔ᵤ v ] Pi π A B ≡ Pi π A′ B′
introPi {u = u} {v = v} dom cod env = let
    ab = raiseAt (u₁⊆u₁⊔u₂ {u₁ = u} {u₂ = v}) (dom env)
    aa = leftTypes dom env
  in related (ETmPi (runₗ ab) _) (ETmPi (runᵣ ab) _) (Layer.PERUnivPi (result ab) λ arg → let
        argEnv = PEREnvExt env (pack aa) (retypeₗ ab aa arg)
        p = raiseAt (u₂⊆u₁⊔u₂ {u₁ = u} {u₂ = v}) (cod argEnv)
      in related (EClosure₁ (runₗ p)) (EClosure₁ (runᵣ p)) (result p))

validPi : Γ ⊨ A ≡ A′ ∷ Univ u → Γ ◁ A ⊨ B ≡ B′ ∷ Univ v →
  Γ ⊨ Pi π A B ≡ Pi π A′ B′ ∷ Univ (u ⊔ᵤ v)
validPi {u = u} {v = v} (_ , dom) (_ , cod) = lsuc (u ⊔ᵤ v) , λ env →
  asTerms (introPi (λ e → asTypes (dom e)) (λ e → asTypes (cod e)) env)

validLam : Γ ⊨ A ≡ A → Γ ◁ A ⊨ a ≡ b ∷ B → Γ ⊨ Lam π a ≡ Lam π b ∷ Pi π A B
validLam (u , dom) (v , body) = (u ⊔ᵤ v) , λ env → let
    wfPi = introPi dom (λ e → types (body e)) env
  in atType wfPi (related ETmLam ETmLam λ r → let
        ab = raiseAt (u₁⊆u₁⊔u₂ {u₁ = u} {u₂ = v}) (dom env)
        aa = leftTypes dom env
        e = PEREnvExt env (pack aa) (retypeₗ ab aa r)
        atType ty b = body e
      in related (EAppBeta (EClosure₁ (runₗ b))) (EAppBeta (EClosure₁ (runᵣ b)))
                 (coherentₗ (result ty) (result (raiseAt (u₂⊆u₁⊔u₂ {u₁ = u} {u₂ = v}) ty)) (result b)))

validApp : Γ ⊨ f ≡ g ∷ Pi π A B → Γ ⊨ a ≡ b ∷ A → Γ ⊨ f ∙[ π ] a ≡ g ∙[ π ] b ∷ B [ idₛ ◀ a ]ₑ
validApp {Γ = Γ} {f = f} {g = g} {π = π} {A = A} {B = B} {a = a} {b = b} (u , Γ⊨f≡g) arg@(_ , Γ⊨a≡b) = u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ u ] f ∙[ π ] a ≡ g ∙[ π ] b ∷ B [ idₛ ◀ a ]ₑ
    proof ρ~θ with Γ⊨f≡g ρ~θ | Γ⊨a≡b ρ~θ | proj₂ (validTrans arg (validSym arg)) ρ~θ
    ...| atType (related (ETmPi ⟦A⟧ρ _) (ETmPi ⟦A⟧θ _) H)
                (related ⟦f⟧ρ ⟦g⟧θ f~g)
       | atType argTy (related ⟦a⟧ρ ⟦b⟧θ a~b)
       | atType argTy′ (related ⟦a⟧ρ′ ⟦a⟧θ a~a) with viewPi H
    ... | piCode dom cod = let
        Aρ~Aθ = related ⟦A⟧ρ ⟦A⟧θ dom
        v~w = retypeₗ argTy Aρ~Aθ a~b
        v′~w′ = retypeₗ argTy′ Aρ~Aθ a~a
        related appₗ appᵣ fa~gb = f~g v~w
        related codₗ _ Ba~Bb = cod v~w
        related codₗ′ codᵣ′ Ba~Ba = cod v′~w′
        ⟦Ba⟧ρ = ETmSubst (ESbExt ESbId ⟦a⟧ρ) (closure₁Inversion codₗ)
        ⟦Ba⟧ρ′ = ETmSubst (ESbExt ESbId ⟦a⟧ρ′) (closure₁Inversion codₗ′)
        ⟦Ba⟧θ = ETmSubst (ESbExt ESbId ⟦a⟧θ) (closure₁Inversion codᵣ′)
        Baρ≡Baρ′ = evalCong refl refl ⟦Ba⟧ρ ⟦Ba⟧ρ′
      in atType (related ⟦Ba⟧ρ′ ⟦Ba⟧θ Ba~Ba)
           (related (ETmApp ⟦f⟧ρ ⟦a⟧ρ appₗ) (ETmApp ⟦g⟧θ ⟦b⟧θ appᵣ) (coherentₗ′ Baρ≡Baρ′ Ba~Bb Ba~Ba fa~gb))

piBeta : Γ ⊨ A ≡ A → Γ ◁ A ⊨ b ≡ b ∷ B → Γ ⊨ a ≡ a ∷ A →
  Γ ⊨ Lam π b ∙[ π ] a ≡ b [ idₛ ◀ a ]ₑ ∷ B [ idₛ ◀ a ]ₑ
piBeta {π = π} Γ⊨A Γ◁A⊨b∷B Γ⊨a∷A = mapRight beta (validApp (validLam Γ⊨A Γ◁A⊨b∷B) Γ⊨a∷A)
  where
    beta : ∀ {a b ρ v} → ⟦ Lam π b ∙[ π ] a ⟧ ρ ⇝ v → ⟦ b [ idₛ ◀ a ]ₑ ⟧ ρ ⇝ v
    beta (ETmApp ETmLam ⟦a⟧ app) = ETmSubst (ESbExt ESbId ⟦a⟧) (closure₁Inversion (applyLam app))

piEta : Γ ⊨ f ≡ f ∷ Pi π A B → Γ ⊨ f ≡ Lam π ((f [ drop 1 ]ₑ) ∙[ π ] Var 0) ∷ Pi π A B
piEta {Γ = Γ} {f = f} {π = π} {A = A} {B = B} (u , fn) = u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ u ] f ≡ Lam π ((f [ drop 1 ]ₑ) ∙[ π ] Var 0) ∷ Pi π A B
    proof env with fn env
    ... | atType ty@(related (ETmPi _ _) (ETmPi _ _) H) tm with viewPi H
    ... | piCode dom cod =
      atType ty (related (runₗ tm) ETmLam λ r → let app = result tm r
        in related (runₗ app)
          (EAppBeta (EClosure₁ (ETmApp (ETmSubst (ESbDropₛ ESbId) (runᵣ tm)) ETmVarᶻ (runᵣ app))))
          (result app))
