{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Rules.Computation where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Completeness.Validity
open import Otus.Semantics.Completeness.Rules.Subst
open import Otus.Semantics.Completeness.Rules.Nat

open Product
open Related
open PropositionalEq

private
  variable
    Γ Δ Ξ Θ : Context
    γ δ ξ : Substitution
    A B a b c f : Term
    x y : ℕ
    ρ θ : Env
    t v : Value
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

sbExtVar : Γ ⊨ Var 0 ≡ Var 0 ∷ A → Γ ⊨ drop 1 ◀ Var 0 ≡ idₛ ⇒ Γ
sbExtVar (_ , p) env = related (ext (runₗ (terms (p env)))) ESbId env
  where
    ext : ∀ {ρ v} → ⟦ Var 0 ⟧ ρ ⇝ v → ⟦ drop 1 ◀ Var 0 ⟧ˢ ρ ⇝ ρ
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

evalLift : ⟦ γ ⟧ˢ ρ ⇝ θ → ⟦ lift γ ⟧ˢ ρ ++ v ⇝ θ ++ v
evalLift g = ESbExt (ESbComp (ESbDropₛ ESbId) g) ETmVarᶻ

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

lamSubst : Δ ⊨ Lam a ≡ Lam a ∷ Pi A B → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ Lam a [ γ ]ₑ ≡ Lam (a [ lift γ ]ₑ) ∷ Pi A B [ γ ]ₑ
lamSubst {Δ} {a} {A} {B} {Γ} {γ} (u , p) g = u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ u ] Lam a [ γ ]ₑ ≡ Lam (a [ lift γ ]ₑ) ∷ Pi A B [ γ ]ₑ
    proof env with g env
    ... | related l r e with p e
    ... | atType ty@(related (ETmPi _ _) (ETmPi _ _) (Layer.PERUnivPi dom cod)) (related ETmLam ETmLam fn) =
      atType (underSb l r ty) (related (ETmSubst l ETmLam) ETmLam λ arg → let app = fn arg
        in related (runₗ app) (liftApp r (runᵣ app)) (result app))
      where
        liftApp : ∀ {θ θ′ w v} → ⟦ γ ⟧ˢ θ ⇝ θ′ → App⟨ VLam (⟨ a ⟩ θ′) ∣ w ⟩⇝ v →
          App⟨ VLam (⟨ a [ lift γ ]ₑ ⟩ θ) ∣ w ⟩⇝ v
        liftApp r (EAppBeta (EClosure₁ t)) = EAppBeta (EClosure₁ (ETmSubst (evalLift r) t))

piSubst : Δ ⊨ Pi A B ≡ Pi A B ∷ Univ u → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ Pi A B [ γ ]ₑ ≡ Pi (A [ γ ]ₑ) (B [ lift γ ]ₑ) ∷ Univ u
piSubst {Δ} {A} {B} {u} {Γ} {γ} (_ , p) g = lsuc u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ lsuc u ] Pi A B [ γ ]ₑ ≡ Pi (A [ γ ]ₑ) (B [ lift γ ]ₑ) ∷ Univ u
    proof env with g env
    ... | related l r e with asTypes (p e)
    ... | related (ETmPi a _) (ETmPi a′ _) (Layer.PERUnivPi dom cod) =
      asTerms (related (ETmSubst l (ETmPi a _)) (ETmPi (ETmSubst r a′) _) (Layer.PERUnivPi dom λ arg →
        let fibers = cod arg in related (runₗ fibers) (liftBody r (runᵣ fibers)) (result fibers)))
      where
        liftBody : ∀ {θ θ′ w v} → ⟦ γ ⟧ˢ θ ⇝ θ′ → ⟦ ⟨ B ⟩ θ′ ⟧⇐ [ w ]ₐ ⇝ v →
          ⟦ ⟨ B [ lift γ ]ₑ ⟩ θ ⟧⇐ [ w ]ₐ ⇝ v
        liftBody r (EClosure₁ t) = EClosure₁ (ETmSubst (evalLift r) t)

sigmaSubst : Δ ⊨ Sigma A B ≡ Sigma A B ∷ Univ u → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ Sigma A B [ γ ]ₑ ≡ Sigma (A [ γ ]ₑ) (B [ lift γ ]ₑ) ∷ Univ u
sigmaSubst {Δ} {A} {B} {u} {Γ} {γ} (_ , p) g = lsuc u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ lsuc u ] Sigma A B [ γ ]ₑ ≡ Sigma (A [ γ ]ₑ) (B [ lift γ ]ₑ) ∷ Univ u
    proof env with g env
    ... | related l r e with asTypes (p e)
    ... | related (ETmSigma a _) (ETmSigma a′ _) (Layer.PERUnivSigma dom cod) =
      asTerms (related (ETmSubst l (ETmSigma a _)) (ETmSigma (ETmSubst r a′) _) (Layer.PERUnivSigma dom λ arg →
        let fibers = cod arg in related (runₗ fibers) (liftBody r (runᵣ fibers)) (result fibers)))
      where
        liftBody : ∀ {θ θ′ w v} → ⟦ γ ⟧ˢ θ ⇝ θ′ → ⟦ ⟨ B ⟩ θ′ ⟧⇐ [ w ]ₐ ⇝ v →
          ⟦ ⟨ B [ lift γ ]ₑ ⟩ θ ⟧⇐ [ w ]ₐ ⇝ v
        liftBody r (EClosure₁ t) = EClosure₁ (ETmSubst (evalLift r) t)

natElimSubst : Δ ◁ Nat ⊨ A ≡ A → Δ ⊨ a ≡ a ∷ A [ idₛ ◀ Zero ]ₑ →
  Δ ◁ Nat ◁ A ⊨ b ≡ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ → Δ ⊨ c ≡ c ∷ Nat → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ NatElim A a b c [ γ ]ₑ ≡ NatElim (A [ lift γ ]ₑ) (a [ γ ]ₑ) (b [ lift (lift γ) ]ₑ) (c [ γ ]ₑ)
    ∷ A [ idₛ ◀ c ]ₑ [ γ ]ₑ
natElimSubst {Δ} {A} {a} {b} {c} {Γ} {γ} (u , dom) (_ , z) (_ , s) (_ , n) g = u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ u ] NatElim A a b c [ γ ]ₑ ≡
        NatElim (A [ lift γ ]ₑ) (a [ γ ]ₑ) (b [ lift (lift γ) ]ₑ) (c [ γ ]ₑ)
        ∷ A [ idₛ ◀ c ]ₑ [ γ ]ₑ
    proof {ρ} {θ} env with g env
    ... | related {ρ′} {θ′} l r e = let
        module C = Cases dom (z e) s e
        t = atNat (n e)
        base = terms (z e)
        lift₁ : ∀ {w v} → ⟦ ⟨ A ⟩ θ′ ⟧⇐ [ w ]ₐ ⇝ v → ⟦ ⟨ A [ lift γ ]ₑ ⟩ θ ⟧⇐ [ w ]ₐ ⇝ v
        lift₁ = λ { (EClosure₁ d) → EClosure₁ (ETmSubst (evalLift r) d) }
        lift₂ : ∀ {w j v} → ⟦ ⟨ b ⟩ θ′ ⟧⇐ [ w ,, j ]ₐ ⇝ v →
          ⟦ ⟨ b [ lift (lift γ) ]ₑ ⟩ θ ⟧⇐ [ w ,, j ]ₐ ⇝ v
        lift₂ = λ { (EClosure₂ d) → EClosure₂ (ETmSubst (evalLift (evalLift r)) d) }
        module NatRec = Elimination u (⟨ A ⟩ ρ′) (⟨ A [ lift γ ]ₑ ⟩ θ) (left base) (right base)
          (⟨ b ⟩ ρ′) (⟨ b [ lift (lift γ) ]ₑ ⟩ θ)
          (λ p → let m = C.motive p in related (runₗ m) (lift₁ (runᵣ m)) (result m))
          C.base (λ p q → let s = C.step p q in related (runₗ s) (lift₂ (runᵣ s)) (result s))
        ih = NatRec.elim (result t)
        ty = underSb l r (underSb (ESbExt ESbId (runₗ t)) (ESbExt ESbId (runᵣ t)) (C.family (result t)))
      in atType ty (related (ETmSubst l (ETmNatElim (runₗ base) (runₗ t) (runₗ ih)))
                            (ETmNatElim (ETmSubst r (runᵣ base)) (ETmSubst r (runᵣ t)) (runᵣ ih)) (result ih))

succSubst : Δ ⊨ Succ a ≡ Succ a ∷ Nat → Γ ⊨ γ ≡ γ ⇒ Δ → Γ ⊨ Succ a [ γ ]ₑ ≡ Succ (a [ γ ]ₑ) ∷ Nat
succSubst (_ , p) g = univ₀ , λ env → let
    s = g env
    t = atNat (p (result s))
  in atType natTypes (related (ETmSubst (runₗ s) (runₗ t)) (dist (runᵣ s) (runᵣ t)) (result t))
  where
    dist : ∀ {a γ ρ θ v} → ⟦ γ ⟧ˢ ρ ⇝ θ → ⟦ Succ a ⟧ θ ⇝ v → ⟦ Succ (a [ γ ]ₑ) ⟧ ρ ⇝ v
    dist g (ETmSucc a) = ETmSucc (ETmSubst g a)
