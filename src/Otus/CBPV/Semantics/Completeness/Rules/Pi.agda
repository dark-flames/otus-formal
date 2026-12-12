{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Semantics.Completeness.Rules.Pi where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped
open import Otus.CBPV.Semantics.Normal
open import Otus.CBPV.Semantics.Completeness.Relation
open import Otus.CBPV.Semantics.Completeness.Validity
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.CBPV.Semantics.Completeness.Rules.Subst

open Product
open PropositionalEq
open Related

private
  variable
    Γ : Context
    A A′ B B′ a b c f g : Tm _
    u v : Universe
    ρ θ : Env

introPi : (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ] A ≡ A′) →
  (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ (Γ ◁ A) → ρ ∣ θ ⊨[ v ] B ≡ B′) →
  ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ⊔ᵤ v ] Pi A B ≡ Pi A′ B′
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
validApp {Γ} {f} {g} {A} {B} {a} {b} (u , Γ⊨f≡g) arg@(_ , Γ⊨a≡b) = u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ u ] f ∙ a ≡ g ∙ b ∷ B [ idₛ ◀ a ]ₑ
    proof ρ~θ with Γ⊨f≡g ρ~θ | Γ⊨a≡b ρ~θ | proj₂ (validTrans arg (validSym arg)) ρ~θ
    ...| atType (related (ETmPi ⟦A⟧ρ _) (ETmPi ⟦A⟧θ _) (Layer.PERUnivPi dom cod))
                (related ⟦f⟧ρ ⟦g⟧θ f~g)
       | atType argTy (related ⟦a⟧ρ ⟦b⟧θ a~b)
       | atType argTy′ (related ⟦a⟧ρ′ ⟦a⟧θ a~a) = let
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
  Γ ⊨ Lam b ∙ a ≡ b [ idₛ ◀ a ]ₑ ∷ B [ idₛ ◀ a ]ₑ
piBeta Γ⊨A Γ◁A⊨b∷B Γ⊨a∷A = mapRight beta (validApp (validLam Γ⊨A Γ◁A⊨b∷B) Γ⊨a∷A)
  where
    beta : ∀ {a b ρ v} → ⟦ Lam b ∙ a ⟧ ρ ⇝ v → ⟦ b [ idₛ ◀ a ]ₑ ⟧ ρ ⇝ v
    beta (ETmApp ETmLam ⟦a⟧ (EAppBeta (EClosure₁ ⟦b⟧))) = ETmSubst (ESbExt ESbId ⟦a⟧) ⟦b⟧

piEta : Γ ⊨ f ≡ f ∷ Pi A B → Γ ⊨ f ≡ Lam ((f [ drop 1 ]ₑ) ∙ Var 0) ∷ Pi A B
piEta {Γ} {f} {A} {B} (u , fn) = u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ u ] f ≡ Lam ((f [ drop 1 ]ₑ) ∙ Var 0) ∷ Pi A B
    proof env with fn env
    ... | atType ty@(related (ETmPi _ _) (ETmPi _ _) (Layer.PERUnivPi dom cod)) tm =
      atType ty (related (runₗ tm) ETmLam λ r → let app = result tm r
        in related (runₗ app)
          (EAppBeta (EClosure₁ (ETmApp (ETmSubst (ESbDropₛ ESbId) (runᵣ tm)) ETmVarᶻ (runᵣ app))))
          (result app))
