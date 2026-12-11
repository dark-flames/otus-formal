{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Rules.Pi where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Validity
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Completeness.Rules.Subst

open Product
open PropositionalEq
open Related

private
  variable
    Γ : Context
    A A′ B B′ a b c f g : Term
    u v : Universe
    ρ θ : Env

introPi : (∀ {ρ θ} → PEREnv Γ ρ θ → TypesAt u ρ θ A A′) →
  (∀ {ρ θ} → PEREnv (Γ ◁ A) ρ θ → TypesAt v ρ θ B B′) →
  ∀ {ρ θ} → PEREnv Γ ρ θ → TypesAt (u ⊔ᵤ v) ρ θ (Pi A B) (Pi A′ B′)
introPi {u = u} {v = v} dom cod env = let
    ab = raiseAt (u₁⊆u₁⊔u₂ {u₁ = u} {u₂ = v}) (dom env)
    aa = leftTypes dom env
  in related (ETmPi (runₗ ab) _) (ETmPi (runᵣ ab) _) (Layer.PERUnivPi (result ab) λ arg → let
        argEnv = PEREnvExt env (pack aa) (retypeₗ ab aa arg)
        p = raiseAt (u₂⊆u₁⊔u₂ {u₁ = u} {u₂ = v}) (cod argEnv)
      in related (EClosure₁ (runₗ p)) (EClosure₁ (runᵣ p)) (result p))

validPi : Γ ⊨ A ≡ A′ ∷ Univ u → Γ ◁ A ⊨ B ≡ B′ ∷ Univ v →
  Γ ⊨ Pi A B ≡ Pi A′ B′ ∷ Univ (u ⊔ᵤ v)
validPi {u = u} {v = v} (_ , dom) (_ , cod) = lsuc (u ⊔ᵤ v) , λ env →
  asTerms (introPi (λ e → asTypes (dom e)) (λ e → asTypes (cod e)) env)

validLam : Γ ⊨ A ≡ A → Γ ◁ A ⊨ a ≡ b ∷ B → Γ ⊨ Lam a ≡ Lam b ∷ Pi A B
validLam (u , dom) (v , body) = (u ⊔ᵤ v) , λ env → let
    wfPi = introPi dom (λ e → types (body e)) env
  in atType wfPi (related ETmLam ETmLam λ r → let
        ab = raiseAt (u₁⊆u₁⊔u₂ {u₁ = u} {u₂ = v}) (dom env)
        aa = leftTypes dom env
        e = PEREnvExt env (pack aa) (retypeₗ ab aa r)
        atType ty b = body e
      in related (EAppBeta (EClosure₁ (runₗ b))) (EAppBeta (EClosure₁ (runᵣ b)))
                 (coherentₗ (result ty) (result (raiseAt (u₂⊆u₁⊔u₂ {u₁ = u} {u₂ = v}) ty)) (result b)))

validApp : Γ ⊨ f ≡ g ∷ Pi A B → Γ ⊨ a ≡ b ∷ A → Γ ⊨ f ∙ a ≡ g ∙ b ∷ B [ idₛ ◀ a ]ₑ
validApp {Γ} {f} {g} {A} {B} {a} {b} (u , fn) argEq@(_ , arg) = u , proof
  where
    proof : ∀ {ρ θ} → PEREnv Γ ρ θ → TermsAt u ρ θ (f ∙ a) (g ∙ b) (B [ idₛ ◀ a ]ₑ)
    proof env with fn env | arg env | proj₂ (validTrans argEq (validSym argEq)) env
    ... | atType (related (ETmPi domₗ _) (ETmPi domᵣ _) (Layer.PERUnivPi dom cod)) f
        | atType argTy a | atType argTy′ a′ = let
        domain = related domₗ domᵣ dom
        r = retypeₗ argTy domain (result a)
        r′ = retypeₗ argTy′ domain (result a′)
        app = result f r
        fibers = cod r
        fibers′ = cod r′
        unclose : ∀ {t ρ v T} → ⟦ ⟨ t ⟩ ρ ⟧⇐ [ v ]ₐ ⇝ T → ⟦ t ⟧ ρ ++ v ⇝ T
        unclose = λ { (EClosure₁ p) → p }
        tyₗ = ETmSubst (ESbExt ESbId (runₗ a)) (unclose (runₗ fibers))
        tyᵣ = ETmSubst (ESbExt ESbId (runᵣ a′)) (unclose (runᵣ fibers′))
        tyₗ′ = ETmSubst (ESbExt ESbId (runₗ a′)) (unclose (runₗ fibers′))
        eq = evalCong refl refl tyₗ tyₗ′
      in atType (related tyₗ′ tyᵣ (result fibers′))
         (related (ETmApp (runₗ f) (runₗ a) (runₗ app))
                  (ETmApp (runᵣ f) (runᵣ a) (runᵣ app))
                  (coherentₗ′ eq (result fibers) (result fibers′) (result app)))

piBeta : Γ ⊨ A ≡ A → Γ ◁ A ⊨ b ≡ b ∷ B → Γ ⊨ a ≡ a ∷ A →
  Γ ⊨ Lam b ∙ a ≡ b [ idₛ ◀ a ]ₑ ∷ B [ idₛ ◀ a ]ₑ
piBeta dom body arg with validApp (validLam dom body) arg
... | u , app = u , λ env → let atType ty t = app env
  in atType ty (related (runₗ t) (beta (runᵣ t)) (result t))
  where
    beta : ∀ {a b ρ v} → ⟦ Lam b ∙ a ⟧ ρ ⇝ v → ⟦ b [ idₛ ◀ a ]ₑ ⟧ ρ ⇝ v
    beta (ETmApp ETmLam a (EAppBeta (EClosure₁ b))) = ETmSubst (ESbExt ESbId a) b

piEta : Γ ⊨ f ≡ f ∷ Pi A B → Γ ⊨ f ≡ Lam ((f [ drop 1 ]ₑ) ∙ Var 0) ∷ Pi A B
piEta {Γ} {f} {A} {B} (u , fn) = u , proof
  where
    proof : ∀ {ρ θ} → PEREnv Γ ρ θ → TermsAt u ρ θ f (Lam ((f [ drop 1 ]ₑ) ∙ Var 0)) (Pi A B)
    proof env with fn env
    ... | atType ty@(related (ETmPi _ _) (ETmPi _ _) (Layer.PERUnivPi dom cod)) tm =
      atType ty (related (runₗ tm) ETmLam λ r → let app = result tm r
        in related (runₗ app)
          (EAppBeta (EClosure₁ (ETmApp (ETmSubst (ESbDropₛ ESbId) (runᵣ tm)) ETmVarᶻ (runᵣ app))))
          (result app))
