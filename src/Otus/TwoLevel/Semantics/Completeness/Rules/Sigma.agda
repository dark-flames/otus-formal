{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Rules.Sigma where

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
open Layer using (PERUnivSig₀; PERUnivSig₁; PERUnivSigma)

private
  variable
    ι : Stage
    Γ Δ : Context
    A A′ B B′ a b c f g p q a′ b′ : Tm _
    γ : Substitution
    u v : Universe
    ρ θ : Env

introSigma : (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ] A ≡ A′) →
  (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ (Γ ◁ A) → ρ ∣ θ ⊨[ v ] B ≡ B′) →
  ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ⊔ᵤ v ] Sigma A B ≡ Sigma A′ B′
introSigma {u = u} {v = v} dom cod env = let
    ab = raiseAt (u₁⊆u₁⊔u₂ {u₁ = u} {u₂ = v}) (dom env)
    aa = leftTypes dom env
  in related (ETmSigma (runₗ ab) _) (ETmSigma (runᵣ ab) _) (Layer.PERUnivSigma (result ab) λ arg → let
        argEnv = PEREnvExt env (pack aa) (retypeₗ ab aa arg)
        p = raiseAt (u₂⊆u₁⊔u₂ {u₁ = u} {u₂ = v}) (cod argEnv)
      in related (EClosure₁ (runₗ p)) (EClosure₁ (runᵣ p)) (result p))

validSigma : Γ ⊨ A ≡ A′ ∷ Univ u → Γ ◁ A ⊨ B ≡ B′ ∷ Univ v →
  Γ ⊨ Sigma A B ≡ Sigma A′ B′ ∷ Univ (u ⊔ᵤ v)
validSigma {u = u} {v = v} (_ , dom) (_ , cod) = lsuc (u ⊔ᵤ v) , λ env →
  asTerms (introSigma (λ e → asTypes (dom e)) (λ e → asTypes (cod e)) env)

sig₀Types : ρ ∣ θ ⊨[ univ₀ ] Sig₀ {ι} ≡ Sig₀
sig₀Types = related ETmSig₀ ETmSig₀ PERUnivSig₀

validSig₀ : Γ ⊨ Sig₀ {ι} ≡ Sig₀ ∷ Univ univ₀
validSig₀ = lsuc univ₀ , λ _ → asTerms sig₀Types

validTuple₀ : Γ ⊨ Tuple₀ {ι} ≡ Tuple₀ ∷ Sig₀
validTuple₀ = univ₀ , λ _ → atType sig₀Types (related ETmTuple₀ ETmTuple₀ PERNil)

validSig₁ : Γ ⊨ A ≡ B ∷ Univ u → Γ ⊨ Sig₁ A ≡ Sig₁ B ∷ Univ u
validSig₁ {u = u} (_ , dom) = lsuc u , λ e → let related l r h = asTypes (dom e)
  in asTerms (related (ETmSig₁ l) (ETmSig₁ r) (PERUnivSig₁ h))

validTuple₁ : Γ ⊨ a ≡ b ∷ A → Γ ⊨ Tuple₁ a ≡ Tuple₁ b ∷ Sig₁ A
validTuple₁ (u , arg) = u , λ e → let atType (related L R D) (related l r h) = arg e
  in atType (related (ETmSig₁ L) (ETmSig₁ R) (PERUnivSig₁ D))
            (related (ETmTuple₁ l) (ETmTuple₁ r) (_ , _ , ESingle , ESingle , h))

validFst₁ : Γ ⊨ p ≡ q ∷ Sig₁ A → Γ ⊨ Fst p ≡ Fst q ∷ A
validFst₁ (u , t) = u , λ e → first (t e)
  where
    first : ∀ {ρ θ ι} {A p q : Entry ι} → ρ ∣ θ ⊨[ u ] p ≡ q ∷ Sig₁ A → ρ ∣ θ ⊨[ u ] Fst p ≡ Fst q ∷ A
    first (atType (related (ETmSig₁ A) (ETmSig₁ B) (PERUnivSig₁ D)) (related p q (_ , _ , l , r , h))) =
      atType (related A B D) (related (ETmFst p l) (ETmFst q r) h)

validSnd₁ : Γ ⊨ p ≡ q ∷ Sig₁ A → Γ ⊨ Snd p ≡ Snd q ∷ Sig₀
validSnd₁ (u , t) = univ₀ , λ e → last (t e)
  where
    last : ∀ {ρ θ ι} {A p q : Entry ι} → ρ ∣ θ ⊨[ u ] p ≡ q ∷ Sig₁ A → ρ ∣ θ ⊨[ univ₀ ] Snd p ≡ Snd q ∷ Sig₀
    last (atType (related (ETmSig₁ _) (ETmSig₁ _) (PERUnivSig₁ _)) (related p q (_ , _ , l , r , h))) =
      atType sig₀Types (related (ETmSnd p l) (ETmSnd q r) PERNil)

sig₁Eta : Γ ⊨ p ≡ p ∷ Sig₁ A → Γ ⊨ p ≡ Tuple₁ (Fst p) ∷ Sig₁ A
sig₁Eta (u , t) = u , λ e → expand (t e)
  where
    expand : ∀ {ρ θ ι} {A p : Entry ι} → ρ ∣ θ ⊨[ u ] p ≡ p ∷ Sig₁ A → ρ ∣ θ ⊨[ u ] p ≡ Tuple₁ (Fst p) ∷ Sig₁ A
    expand (atType D@(related (ETmSig₁ _) (ETmSig₁ _) (PERUnivSig₁ _)) (related p q (a , b , l , r , h))) =
      atType D (related p (ETmTuple₁ (ETmFst q r)) (a , b , l , ESingle , h))

validPair : Γ ⊨ A ≡ A → Γ ◁ A ⊨ B ≡ B → Γ ⊨ a ≡ a′ ∷ A → Γ ⊨ b ≡ b′ ∷ B [ idₛ ◀ a ]ₑ →
  Γ ⊨ Pair a b ≡ Pair a′ b′ ∷ Sigma A B
validPair {Γ = Γ} {A = A} {B = B} {a = a} {a′ = a′} {b = b} {b′ = b′} (u , dom) (v , cod) (_ , x) (_ , y) = u ⊔ᵤ v , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ u ⊔ᵤ v ] Pair a b ≡ Pair a′ b′ ∷ Sigma A B
    proof e with introSigma dom cod e | x e | y e
    ... | S@(related (ETmSigma A _) (ETmSigma A′ _) (PERUnivSigma D C))
        | atType X (related l r h) | atType Y (related m n k) = let
        arg = retypeₗ X (related A A′ D) h
        F = C arg
        L = ETmSubst (ESbExt ESbId l) (closure₁Inversion (runₗ F))
        tail = coherentₗ′ (evalCong refl refl (runₗ Y) L) (result Y) (result F) k
      in atType S (related (ETmPair l m) (ETmPair r n) (_ , _ , _ , _ , EPair , EPair , arg , tail))

validFst : Γ ⊨ p ≡ q ∷ Sigma A B → Γ ⊨ Fst p ≡ Fst q ∷ A
validFst (u , t) = u , λ e → first (t e)
  where
    first : ∀ {ρ θ ι} {A B p q : Entry ι} → ρ ∣ θ ⊨[ u ] p ≡ q ∷ Sigma A B → ρ ∣ θ ⊨[ u ] Fst p ≡ Fst q ∷ A
    first (atType (related (ETmSigma A _) (ETmSigma A′ _) (PERUnivSigma D _))
                  (related p q (_ , _ , _ , _ , l , r , h , _))) =
      atType (related A A′ D) (related (ETmFst p l) (ETmFst q r) h)

-- The conclusion uses the left projection on both sides. Evaluate
-- that projection in both environments and transport the tail PER.
validSnd : Γ ⊨ p ≡ q ∷ Sigma A B → Γ ⊨ Snd p ≡ Snd q ∷ B [ idₛ ◀ Fst p ]ₑ
validSnd {Γ = Γ} {p = p} {q = q} {A = A} {B = B} t@(u , run) = u , proof
  where
    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ u ] Snd p ≡ Snd q ∷ B [ idₛ ◀ Fst p ]ₑ
    proof e with run e | proj₂ (validFst (validTrans t (validSym t))) e
    ... | atType (related (ETmSigma A _) (ETmSigma A′ _) (PERUnivSigma D C))
                 (related p q (_ , _ , _ , _ , l , r , h , k))
        | atType X (related a a′ v) = let
        F = C h
        G = C (retypeₗ X (related A A′ D) v)
        L = ETmSubst (ESbExt ESbId (ETmFst p l)) (closure₁Inversion (runₗ F))
        L′ = ETmSubst (ESbExt ESbId a) (closure₁Inversion (runₗ G))
        R′ = ETmSubst (ESbExt ESbId a′) (closure₁Inversion (runᵣ G))
        tail = coherentₗ′ (evalCong refl refl L L′) (result F) (result G) k
      in atType (related L′ R′ (result G)) (related (ETmSnd p l) (ETmSnd q r) tail)

sigmaEta : Γ ⊨ p ≡ p ∷ Sigma A B → Γ ⊨ p ≡ Pair (Fst p) (Snd p) ∷ Sigma A B
sigmaEta (u , t) = u , λ e → expand (t e)
  where
    expand : ∀ {ρ θ ι} {A B p : Entry ι} → ρ ∣ θ ⊨[ u ] p ≡ p ∷ Sigma A B →
      ρ ∣ θ ⊨[ u ] p ≡ Pair (Fst p) (Snd p) ∷ Sigma A B
    expand (atType D@(related (ETmSigma _ _) (ETmSigma _ _) (PERUnivSigma _ _))
                   (related p q (a , b , c , d , l , r , h , k))) =
      atType D (related p (ETmPair (ETmFst q r) (ETmSnd q r)) (a , b , c , d , l , EPair , h , k))

sndBeta : Γ ⊨ a ≡ a ∷ A → Γ ⊨ b ≡ b ∷ B [ idₛ ◀ a ]ₑ →
  Γ ⊨ Snd (Pair a b) ≡ b ∷ B [ idₛ ◀ a ]ₑ
sndBeta (_ , x) (u , y) = u , λ e → let
    atType Y (related l r h) = y e
  in atType Y (related (ETmSnd (ETmPair (runₗ (terms (x e))) l) EPair) r h)
