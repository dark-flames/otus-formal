{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Rules.Computation where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Completeness.Validity
open import Otus.TwoLevel.Semantics.Completeness.Rules.Subst

open import Otus.TwoLevel.Semantics.Completeness.Rules.Pi using (viewPi; piCode; applyLam)

open Product
open Related
open PropositionalEq

private
  variable
    ι : Stage
    π : Arrow _ _
    Γ Δ Ξ Θ : Context
    γ δ ξ : Substitution
    A B a b c f : Tm _
    x y : ℕ
    ρ θ : Env
    t v : Dom _
    u : Universe

sbMapRight : (∀ {ρ θ} → ⟦ δ ⟧ˢ ρ ⇝ θ → ⟦ ξ ⟧ˢ ρ ⇝ θ) → Γ ⊨ γ ≡ δ ⇒ Δ → Γ ⊨ γ ≡ ξ ⇒ Δ
sbMapRight f p env = let r = p env in related (runₗ r) (f (runᵣ r)) (result r)

sbConv : ∀ {δ} → Γ ⊨ γ ≡ δ ⇒ Δ → ⊨ Δ ≡ Ξ → Γ ⊨ γ ≡ δ ⇒ Ξ
sbConv p (to , _) env = let r = p env in related (runₗ r) (runᵣ r) (to (result r))

sbAssoc : Ξ ⊨ ξ ≡ ξ ⇒ Θ → Δ ⊨ δ ≡ δ ⇒ Ξ → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ ξ ∘ δ ∘ γ ≡ ξ ∘ (δ ∘ γ) ⇒ Θ
sbAssoc p q r = sbMapRight (λ { (ESbComp g (ESbComp d x)) → ESbComp (ESbComp g d) x }) (sbComp (sbComp p q) r)

sbIdₗ : Δ ⊨ idₛ ≡ idₛ ⇒ Ξ → Γ ⊨ γ ≡ γ ⇒ Δ → Γ ⊨ idₛ ∘ γ ≡ γ ⇒ Ξ
sbIdₗ p q = sbMapRight (λ { (ESbComp g ESbId) → g }) (sbComp p q)

sbIdᵣ : Δ ⊨ γ ≡ γ ⇒ Ξ → Γ ⊨ idₛ ≡ idₛ ⇒ Δ → Γ ⊨ γ ∘ idₛ ≡ γ ⇒ Ξ
sbIdᵣ p q = sbMapRight (λ { (ESbComp ESbId g) → g }) (sbComp p q)

sbExtVar : Γ ⊨ Var {ι} 0 ≡ Var 0 ∷ A → Γ ⊨ drop 1 ◀ Var {ι} 0 ≡ idₛ ⇒ Γ
sbExtVar (_ , p) env = related (ext (runₗ (terms (p env)))) ESbId env
  where
    ext : ∀ {ι ρ v} → ⟦ Var {ι} 0 ⟧ ρ ⇝ v → ⟦ drop 1 ◀ Var {ι} 0 ⟧ˢ ρ ⇝ ρ
    ext ETmVarᶻ = ESbExt (ESbDropₛ ESbId) ETmVarᶻ

sbDropExt : Δ ⊨ drop 1 ≡ drop 1 ⇒ Ξ → Γ ⊨ γ ◀ a ≡ γ ◀ a ⇒ Δ → Γ ⊨ drop 1 ∘ γ ◀ a ≡ γ ⇒ Ξ
sbDropExt p q = sbMapRight (λ { (ESbComp (ESbExt g _) (ESbDropₛ ESbId)) → g }) (sbComp p q)

sbDropComp : Δ ⊨ drop x ≡ drop x ⇒ Ξ → Γ ⊨ drop 1 ≡ drop 1 ⇒ Δ → Γ ⊨ drop x ∘ drop 1 ≡ drop (suc x) ⇒ Ξ
sbDropComp p q = sbMapRight combine (sbComp p q)
  where
    combine : ∀ {x ρ θ} → ⟦ drop x ∘ drop 1 ⟧ˢ ρ ⇝ θ → ⟦ drop (suc x) ⟧ˢ ρ ⇝ θ
    combine (ESbComp (ESbDropₛ ESbId) d) = weakenDrop d

sbExtComp : Δ ⊨ δ ◀ a ≡ δ ◀ a ⇒ Ξ → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ δ ◀ a ∘ γ ≡ (δ ∘ γ) ◀ a [ γ ]ₑ ⇒ Ξ
sbExtComp p q = sbMapRight (λ { (ESbComp g (ESbExt d a)) → ESbExt (ESbComp g d) (ETmSubst g a) }) (sbComp p q)

evalLift : ∀ {v : Bound ι} → ⟦ γ ⟧ˢ ρ ⇝ θ → ⟦ lift ι γ ⟧ˢ ρ ++ v ⇝ θ ++ v
evalLift g = ESbExt (ESbComp (ESbDropₛ ESbId) g) ETmVarᶻ

lookupExt : ∀ {ι} {a : Entry ι} {γ ρ t} →
  ⟦ Var 0 [ γ ◀ a ]ₑ ⟧ ρ ⇝ t → ⟦ a ⟧ ρ ⇝ t
lookupExt {𝕠} (ETmSubst (ESbExt _ a) ETmVarᶻ) = a
lookupExt {𝕞} (ETmSubst (ESbExt _ a) ETmVarᶻ) = a

varDrop : ⟦ drop y ⟧ˢ ρ ⇝ θ → ⟦ Var x ⟧ θ ⇝ v → ⟦ Var (y + x) ⟧ ρ ⇝ v
varDrop ESbId a = a
varDrop {y = suc y} {x = x} (ESbDropₛ g) a rewrite ≡-sym (+-suc y x) = varDrop g (ETmVarˢ a _)

tmSubstId : Γ ⊨ a ≡ a ∷ A → Γ ⊨ a [ idₛ ]ₑ ≡ a ∷ A
tmSubstId (u , q) = u , λ env → let atType ty t = q env
  in atType ty (related (ETmSubst ESbId (runₗ t)) (runᵣ t) (result t))

tmSubstSubst : Ξ ⊨ a ≡ a ∷ A → Δ ⊨ δ ≡ δ ⇒ Ξ → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ a [ δ ]ₑ [ γ ]ₑ ≡ a [ δ ∘ γ ]ₑ ∷ A [ δ ∘ γ ]ₑ
tmSubstSubst q d g = validSym (mapRight (λ { (ETmSubst (ESbComp g d) t) → ETmSubst g (ETmSubst d t) })
                               (tmSubst q (sbComp d g)))

lamSubst : Δ ⊨ Lam π a ≡ Lam π a ∷ Pi π A B → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ Lam π a [ γ ]ₑ ≡ Lam π (a [ liftAt A γ ]ₑ) ∷ Pi π A B [ γ ]ₑ
lamSubst {Δ = Δ} {π = π} {a = a} {A = A} {B = B} {Γ = Γ} {γ = γ} (u , p) g = u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ u ] Lam π a [ γ ]ₑ ≡ Lam π (a [ liftAt A γ ]ₑ) ∷ Pi π A B [ γ ]ₑ
    proof env with g env
    ... | related l r e with p e
    ... | atType ty@(related (ETmPi _ _) (ETmPi _ _) H) (related ETmLam ETmLam fn) with viewPi H
    ... | piCode dom cod =
      atType (underSb l r ty) (related (ETmSubst l ETmLam) ETmLam λ arg → let app = fn arg
        in related (runₗ app) (liftApp r (runᵣ app)) (result app))
      where
        liftApp : ∀ {θ θ′ v} {w : Arg π} → ⟦ γ ⟧ˢ θ ⇝ θ′ → App⟨ VLam π (⟨ a ⟩ θ′) ∣ w ⟩⇝ v →
          App⟨ VLam π (⟨ a [ liftAt A γ ]ₑ ⟩ θ) ∣ w ⟩⇝ v
        liftApp r app = EAppBeta (EClosure₁ (ETmSubst (evalLift r) (closure₁Inversion (applyLam app))))

piSubst : Δ ⊨ Pi π A B ≡ Pi π A B ∷ Univ u → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ Pi π A B [ γ ]ₑ ≡ Pi π (A [ γ ]ₑ) (B [ liftAt A γ ]ₑ) ∷ Univ u
piSubst {Δ = Δ} {π = π} {A = A} {B = B} {u = u} {Γ = Γ} {γ = γ} (_ , p) g = lsuc u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ lsuc u ] Pi π A B [ γ ]ₑ ≡ Pi π (A [ γ ]ₑ) (B [ liftAt A γ ]ₑ) ∷ Univ u
    proof env with g env
    ... | related l r e with asTypes (p e)
    ... | related (ETmPi a _) (ETmPi a′ _) H with viewPi H
    ... | piCode dom cod =
      asTerms (related (ETmSubst l (ETmPi a _)) (ETmPi (ETmSubst r a′) _) (Layer.PERUnivPi dom λ arg →
        let fibers = cod arg in related (runₗ fibers) (liftBody r (runᵣ fibers)) (result fibers)))
      where
        liftBody : ∀ {θ θ′ v} {w : Arg π} → ⟦ γ ⟧ˢ θ ⇝ θ′ → ⟦ ⟨ B ⟩ θ′ ⟧⇐ [ w ]ₐ ⇝ v →
          ⟦ ⟨ B [ liftAt A γ ]ₑ ⟩ θ ⟧⇐ [ w ]ₐ ⇝ v
        liftBody r (EClosure₁ t) = EClosure₁ (ETmSubst (evalLift r) t)

sigmaSubst : ∀ {A B : Entry ι} → Δ ⊨ Sigma A B ≡ Sigma A B ∷ Univ u → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ Sigma A B [ γ ]ₑ ≡ Sigma (A [ γ ]ₑ) (B [ liftAt A γ ]ₑ) ∷ Univ u
sigmaSubst {ι = ι} {Δ = Δ} {u = u} {Γ = Γ} {γ = γ} {A = A} {B = B} (_ , p) g = lsuc u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ lsuc u ] Sigma A B [ γ ]ₑ ≡ Sigma (A [ γ ]ₑ) (B [ liftAt A γ ]ₑ) ∷ Univ u
    proof env with g env
    ... | related l r e with asTypes (p e)
    ... | related (ETmSigma a _) (ETmSigma a′ _) (Layer.PERUnivSigma dom cod) =
      asTerms (related (ETmSubst l (ETmSigma a _)) (ETmSigma (ETmSubst r a′) _) (Layer.PERUnivSigma dom λ arg →
        let fibers = cod arg in related (runₗ fibers) (liftBody r (runᵣ fibers)) (result fibers)))
      where
        liftBody : ∀ {θ θ′ v} {w : Bound ι} → ⟦ γ ⟧ˢ θ ⇝ θ′ → ⟦ ⟨ B ⟩ θ′ ⟧⇐ [ w ]ₐ ⇝ v →
          ⟦ ⟨ B [ liftAt A γ ]ₑ ⟩ θ ⟧⇐ [ w ]ₐ ⇝ v
        liftBody r (EClosure₁ t) = EClosure₁ (ETmSubst (evalLift r) t)
