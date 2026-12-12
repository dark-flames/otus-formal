{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Rules.Subst where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Completeness.Validity

open Product
open PropositionalEq
open Related

private
  variable
    Γ Δ Ξ Θ : Context
    γ γ₁ γ₂ δ δ₁ δ₂ ξ : Substitution
    A B a b : Tm _
    x y : ℕ
    ρ θ ρ′ θ′ : Env
    u : Universe

sbSym : Γ ⊨ γ ≡ δ ⇒ Δ → Γ ⊨ δ ≡ γ ⇒ Δ
sbSym eq env = let r = eq (envSym env) in related (runᵣ r) (runₗ r) (envSym (result r))

sbTrans : Γ ⊨ γ ≡ δ ⇒ Δ → Γ ⊨ δ ≡ ξ ⇒ Δ → Γ ⊨ γ ≡ ξ ⇒ Δ
sbTrans p q env with p (envTrans env (envSym env)) | q env
... | related l m e | related n r e′ with evalSbCong refl refl m n
... | refl = related l r (envTrans e e′)

sbLeft : Γ ⊨ γ ≡ δ ⇒ Δ → Γ ⊨ γ ≡ γ ⇒ Δ
sbLeft p = sbTrans p (sbSym p)

sbId : Γ ⊨ idₛ ≡ idₛ ⇒ Γ
sbId env = related ESbId ESbId env

weakenDrop : ∀ {x ρ θ ι} {v : Bound ι} → ⟦ drop x ⟧ˢ ρ ⇝ θ → ⟦ drop (suc x) ⟧ˢ ρ ++ v ⇝ θ
weakenDrop ESbId = ESbDropₛ ESbId
weakenDrop (ESbDropₛ p) = ESbDropₛ (weakenDrop p)

sbDrop : Γ ⊨ drop x ≡ drop x ⇒ Δ → Γ ◁ A ⊨ drop (suc x) ≡ drop (suc x) ⇒ Δ
sbDrop p (PEREnvExt env _ _) = let r = p env
    -- Drop the newest binding before performing the remaining weakening.
  in related (weakenDrop (runₗ r)) (weakenDrop (runᵣ r)) (result r)

sbComp : Δ ⊨ δ₁ ≡ δ₂ ⇒ Ξ → Γ ⊨ γ₁ ≡ γ₂ ⇒ Δ → Γ ⊨ δ₁ ∘ γ₁ ≡ δ₂ ∘ γ₂ ⇒ Ξ
sbComp d g env = let r = g env
                     s = d (result r)
  in related (ESbComp (runₗ r) (runₗ s)) (ESbComp (runᵣ r) (runᵣ s)) (result s)

underSb : ⟦ γ ⟧ˢ ρ ⇝ ρ′ → ⟦ δ ⟧ˢ θ ⇝ θ′ → ρ′ ∣ θ′ ⊨[ u ] A ≡ B →
  ρ ∣ θ ⊨[ u ] A [ γ ]ₑ ≡ B [ δ ]ₑ
underSb l r p = related (ETmSubst l (runₗ p)) (ETmSubst r (runᵣ p)) (result p)

tmSubst : Δ ⊨ a ≡ b ∷ A → Γ ⊨ γ₁ ≡ γ₂ ⇒ Δ → Γ ⊨ a [ γ₁ ]ₑ ≡ b [ γ₂ ]ₑ ∷ A [ γ₁ ]ₑ
tmSubst (u , p) g = u , λ env → let
    s = g env
    t = sbLeft g env
    atType ty tm = p (result s)
    atType ty′ _ = p (result t)
    A₁₂ = underSb (runₗ s) (runᵣ s) ty
    A₁₁ = underSb (runₗ t) (runᵣ t) ty′
  in atType A₁₁ (related (ETmSubst (runₗ s) (runₗ tm)) (ETmSubst (runᵣ s) (runᵣ tm))
       (retypeₗ A₁₂ A₁₁ (result tm)))

sbExt : Γ ⊨ γ₁ ≡ γ₂ ⇒ Δ → Δ ⊨ A ≡ A → Γ ⊨ a ≡ b ∷ A [ γ₁ ]ₑ →
  Γ ⊨ γ₁ ◀ a ≡ γ₂ ◀ b ⇒ Δ ◁ A
sbExt g (u , p) (_ , q) env = let
    s = g env
    dom = p (result s)
    atType ty tm = q env
    membership = retypeₗ ty (underSb (runₗ s) (runᵣ s) dom) (result tm)
  in related (ESbExt (runₗ s) (runₗ tm)) (ESbExt (runᵣ s) (runᵣ tm))
       (PEREnvExt (result s) (pack dom) membership)

validVarZero : Γ ⊨ A ≡ A → Γ ◁ A ⊨ Var 0 ≡ Var 0 ∷ A [ drop 1 ]ₑ
validVarZero (u , p) = u , λ where
  (PEREnvExt env A₁₂ r) → let ty = p env
    in atType (underSb (ESbDropₛ ESbId) (ESbDropₛ ESbId) ty)
       (related ETmVarᶻ ETmVarᶻ (interpCoherentₗ A₁₂ (pack ty) r))

validVarSuc : Γ ⊨ Var x ≡ Var x ∷ A → Γ ◁ B ⊨ Var (suc x) ≡ Var (suc x) ∷ A [ drop 1 ]ₑ
validVarSuc (u , p) = u , λ where
  (PEREnvExt env _ _) → let atType ty tm = p env
    in atType (underSb (ESbDropₛ ESbId) (ESbDropₛ ESbId) ty)
       (related (ETmVarˢ (runₗ tm) _) (ETmVarˢ (runᵣ tm) _) (result tm))

ctxExt : ⊨ Γ ≡ Δ → Γ ⊨ A ≡ B → Δ ⊨ B ≡ A → ⊨ Γ ◁ A ≡ Δ ◁ B
ctxExt (to , from) (u , ab) (v , ba) = ext to ab , ext from ba
  where
    ext : ∀ {Γ Δ A B u} → (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ~ θ ∈ ⟦Ctx⟧ Δ) →
      (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ] A ≡ B) →
      ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ (Γ ◁ A) → ρ ~ θ ∈ ⟦Ctx⟧ (Δ ◁ B)
    ext f eq (PEREnvExt env ty r) = let
        AB = pack (eq env)
        BB = interpTrans (interpSym (pack (eq (envTrans env (envSym env))))) AB
      in PEREnvExt (f env) BB (interpCoherentᵣ AB BB (interpCoherentₗ ty AB r))
