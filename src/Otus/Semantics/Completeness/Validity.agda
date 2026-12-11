{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Validity where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Completeness.Relation.Univ
open import Otus.Semantics.Completeness.Relation.Env
open import Otus.Semantics.Completeness.Relation.Interpretation

open PropositionalEq
open Product
open Related

private
  variable
    Γ Δ Ξ : Context
    ρ θ ξ : Env
    A B C a b c : Term
    γ δ : Substitution
    u u′ : Universe
    v w : Value

TypesAt : Universe → Env → Env → Type → Type → Set
TypesAt u ρ θ A B = Related (⟦ A ⟧ ρ ⇝_) (⟦ B ⟧ θ ⇝_) (PERUniv u)

pack : TypesAt u ρ θ A B → TypeInterp ρ θ A B
pack {u} (related l r p) = related l r (typeEq u p)

record TermsAt (u : Universe) (ρ θ : Env) (a b A : Term) : Set where
  constructor atType
  field
    types : TypesAt u ρ θ A A
    terms : Related (⟦ a ⟧ ρ ⇝_) (⟦ b ⟧ θ ⇝_) (At.El u (result types))

open TermsAt public

infix 4 _⊨_≡_ _⊨_≡_∷_ _⊨_≡_⇒_ ⊨_≡_

_⊨_≡_ : Context → Type → Type → Set
Γ ⊨ A ≡ B = Σ[ u ∈ Universe ] (∀ {ρ θ} → PEREnv Γ ρ θ → TypesAt u ρ θ A B)

_⊨_≡_∷_ : Context → Term → Term → Type → Set
Γ ⊨ a ≡ b ∷ A = Σ[ u ∈ Universe ] (∀ {ρ θ} → PEREnv Γ ρ θ → TermsAt u ρ θ a b A)

_⊨_≡_⇒_ : Context → Substitution → Substitution → Context → Set
Γ ⊨ γ ≡ δ ⇒ Δ = ∀ {ρ θ} → PEREnv Γ ρ θ → Related (⟦ γ ⟧ˢ ρ ⇝_) (⟦ δ ⟧ˢ θ ⇝_) (PEREnv Δ)

⊨_≡_ : Context → Context → Set
⊨ Γ ≡ Δ = (∀ {ρ θ} → PEREnv Γ ρ θ → PEREnv Δ ρ θ) × (∀ {ρ θ} → PEREnv Δ ρ θ → PEREnv Γ ρ θ)

infix 4 ⊨_
⊨_ : Context → Set
⊨ Γ = Σ[ ρ ∈ Env ] Σ[ x ∈ ℕ ] ↑ Γ ⇝ ρ × ∥ ρ ∥≡ x × PEREnv Γ ρ ρ

pattern ctxValid ρ x ↑Γ⇝ρ ∥ρ∥≡x ρ~ρ = ρ , x , ↑Γ⇝ρ , ∥ρ∥≡x , ρ~ρ

-- Type interpretations are unique up to pointwise equivalence of their PERs.
retypeₗ : ∀ {θ′} → (p : TypesAt u ρ θ A B) (q : TypesAt u′ ρ θ′ A C) →
  At.El u (result p) v w → At.El u′ (result q) v w
retypeₗ p q = interpCoherentₗ (pack p) (pack q)

retypeᵣ : ∀ {ρ′} → (p : TypesAt u ρ θ A B) (q : TypesAt u′ ρ′ θ C B) →
  At.El u (result p) v w → At.El u′ (result q) v w
retypeᵣ p q = interpCoherentᵣ (pack p) (pack q)

symTypes : TypesAt u ρ θ A B → TypesAt u θ ρ B A
symTypes {u} (related l r p) = related r l (UnivProperties.symTy u p)

raiseAt : u ⊆ u′ → TypesAt u ρ θ A B → TypesAt u′ ρ θ A B
raiseAt incl (related l r p) = related l r (raiseTypes incl p)

transTypes : TypesAt u ρ θ A B → TypesAt u θ ξ B C → TypesAt u ρ ξ A C
transTypes {u} p q with evalCong refl refl (runᵣ p) (runₗ q)
... | refl = related (runₗ p) (runᵣ q) (UnivProperties.transTy u (result p) (result q))

leftTypes : (∀ {ρ θ} → PEREnv Γ ρ θ → TypesAt u ρ θ A B) →
  ∀ {ρ θ} → PEREnv Γ ρ θ → TypesAt u ρ θ A A
leftTypes eq env = transTypes (eq env) (symTypes (eq (envTrans (envSym env) env)))

validSym : Γ ⊨ a ≡ b ∷ A → Γ ⊨ b ≡ a ∷ A
validSym (u , Γ⊨a≡b∷A) = u , λ ρ~θ → let
    atType Aθ~Aρ (related ⟦a⟧θ⇝v ⟦b⟧ρ⇝w v~w) = Γ⊨a≡b∷A (envSym ρ~θ)
    w~v = UnivProperties.flipEl u (result Aθ~Aρ) v~w
  in atType (symTypes Aθ~Aρ) (related ⟦b⟧ρ⇝w ⟦a⟧θ⇝v w~v)

validTrans : Γ ⊨ a ≡ b ∷ A → Γ ⊨ b ≡ c ∷ A → Γ ⊨ a ≡ c ∷ A
validTrans (u , Γ⊨a≡b∷A) (u′ , Γ⊨b≡c∷A) = u′ , λ ρ~θ → let
    ρ~ρ = envTrans ρ~θ (envSym ρ~θ)
    atType Aρ~Aρ (related ⟦a⟧ρ⇝v ⟦b⟧ρ⇝w v~w) = Γ⊨a≡b∷A ρ~ρ
    atType Aρ~Aθ (related ⟦b⟧ρ⇝w′ ⟦c⟧θ⇝z w′~z) = Γ⊨b≡c∷A ρ~θ
    w≡w′ = evalCong refl refl ⟦b⟧ρ⇝w ⟦b⟧ρ⇝w′
    w~z = ~-convₗ (⟦El⟧ (result Aρ~Aθ)) w≡w′ w′~z
    v~z = UnivProperties.transEl u′ (result Aρ~Aθ) (retypeₗ Aρ~Aρ Aρ~Aθ v~w) w~z
  in atType Aρ~Aθ (related ⟦a⟧ρ⇝v ⟦c⟧θ⇝z v~z)

validConv : Γ ⊨ a ≡ b ∷ A → Γ ⊨ A ≡ B → Γ ⊨ a ≡ b ∷ B
validConv (u , Γ⊨a≡b∷A) (u′ , Γ⊨A≡B) = u′ , λ ρ~θ → let
    atType Aρ~Aθ (related ⟦a⟧ρ⇝v ⟦b⟧θ⇝w v~w) = Γ⊨a≡b∷A ρ~θ
    Aρ~Bθ = Γ⊨A≡B ρ~θ
    Bρ~Aρ = symTypes (Γ⊨A≡B (envTrans ρ~θ (envSym ρ~θ)))
    Bρ~Bθ = transTypes Bρ~Aρ Aρ~Bθ
    v~w∈B = retypeᵣ Aρ~Bθ Bρ~Bθ (retypeₗ Aρ~Aθ Aρ~Bθ v~w)
  in atType Bρ~Bθ (related ⟦a⟧ρ⇝v ⟦b⟧θ⇝w v~w∈B)

univTypes : ∀ u → TypesAt (lsuc u) ρ θ (Univ u) (Univ u)
univTypes (univ i) = related ETmUniv ETmUniv (U-in-U i)

asTypes : TermsAt u′ ρ θ A B (Univ u) → TypesAt u ρ θ A B
asTypes (atType (related ETmUniv ETmUniv p) (related l r eq)) = related l r (decodeUniv p eq)

asTerms : TypesAt u ρ θ A B → TermsAt (lsuc u) ρ θ A B (Univ u)
asTerms {u = univ i} (related l r eq) = atType (univTypes (univ i)) (related l r eq)

validCtxExt : ⊨ Γ → Γ ⊨ A ≡ A → ⊨ (Γ ◁ A)
validCtxExt (ctxValid ρ x ↑Γ⇝ρ ∥ρ∥≡x ρ~ρ) (u , Γ⊨A) with Γ⊨A ρ~ρ
... | A~A with evalCong refl refl (runₗ A~A) (runᵣ A~A)
...   | refl = let
    varX~varX = Readback.reflectNe u (result A~A) (λ k → _ , RbNVar {y = x} , RbNVar)
    ↑Γ◁A⇝ρ′ = ECExt ↑Γ⇝ρ (runₗ A~A) ∥ρ∥≡x
    ρ′~ρ′ = PEREnvExt ρ~ρ (pack A~A) varX~varX
  in ctxValid _ (suc x) ↑Γ◁A⇝ρ′ (ESExt ∥ρ∥≡x) ρ′~ρ′

complete : ⊨ Γ → Γ ⊨ a ≡ b ∷ A → Σ[ c ∈ Term ] (Γ ⊢ a ∷ A ⇓ c) × (Γ ⊢ b ∷ A ⇓ c)
complete (ctxValid ρ x ↑Γ⇝ρ ∥ρ∥≡x ρ~ρ) (u , Γ⊨a≡b∷A) = let
    atType A~A a~b = Γ⊨a≡b∷A ρ~ρ
    c , ⌈v⌉≡c , ⌈w⌉≡c = Readback.readTerm u (result A~A) (result a~b) x
    Γ⊢a⇓c = nbe ↑Γ⇝ρ ∥ρ∥≡x (runₗ A~A) (runₗ a~b) ⌈v⌉≡c
    Γ⊢b⇓c = nbe ↑Γ⇝ρ ∥ρ∥≡x (runᵣ A~A) (runᵣ a~b) ⌈w⌉≡c
  in c , Γ⊢a⇓c , Γ⊢b⇓c

-- Computational rules that preserve the evaluated value can reuse its PER witness.
mapRight : (∀ {θ t} → ⟦ b ⟧ θ ⇝ t → ⟦ c ⟧ θ ⇝ t) → Γ ⊨ a ≡ b ∷ A → Γ ⊨ a ≡ c ∷ A
mapRight f (u , p) = u , λ env → let atType ty t = p env
  in atType ty (related (runₗ t) (f (runᵣ t)) (result t))
