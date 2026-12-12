{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Validity where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.TwoLevel.Semantics.Completeness.Relation.Neutral using (varNe)
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.TwoLevel.Semantics.Completeness.Relation.Env
open import Otus.TwoLevel.Semantics.Completeness.Relation.Interpretation

open PropositionalEq
open Product
open Related

private
  variable
    s : Sort
    Γ Δ Ξ : Context
    ρ θ ξ : Env
    A B C a b c : Tm _
    γ δ : Substitution
    u u′ : Universe
    v w : Dom _

-- Evaluate the left expression in ρ and the right one in θ. The index u
-- fixes the universe in which their types are compared.
infix 4 TypesAt TermsAt
syntax TypesAt u ρ θ A B = ρ ∣ θ ⊨[ u ] A ≡ B
syntax TermsAt u ρ θ a b A = ρ ∣ θ ⊨[ u ] a ≡ b ∷ A

TypesAt : ∀ {s} → Universe → Env → Env → Tm s → Tm s → Set
TypesAt u ρ θ A B = Related (⟦ A ⟧ ρ ⇝_) (⟦ B ⟧ θ ⇝_) (PERUniv u)

pack : ∀ {s u ρ θ} {A B : Tm s} → ρ ∣ θ ⊨[ u ] A ≡ B → ρ ∣ θ ⊨ A ≡ B
pack {u = u} (related l r p) = related l r (typeEq u p)

record TermsAt {s : Sort} (u : Universe) (ρ θ : Env) (a b A : Tm s) : Set where
  constructor atType
  field
    -- A can evaluate to different values in ρ and θ. Their relation
    -- determines which element relation compares a and b.
    types : ρ ∣ θ ⊨[ u ] A ≡ A
    terms : Related (⟦ a ⟧ ρ ⇝_) (⟦ b ⟧ θ ⇝_) (At.El u (result types))

open TermsAt public

infix 4 _⊨_≡_ _⊨_≡_∷_ _⊨_≡_⇒_ ⊨_≡_

_⊨_≡_ : ∀ {s} → Context → Tm s → Tm s → Set
Γ ⊨ A ≡ B = Σ[ u ∈ Universe ] (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ] A ≡ B)

_⊨_≡_∷_ : ∀ {s} → Context → Tm s → Tm s → Tm s → Set
Γ ⊨ a ≡ b ∷ A = Σ[ u ∈ Universe ] (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ] a ≡ b ∷ A)

_⊨_≡_⇒_ : Context → Substitution → Substitution → Context → Set
Γ ⊨ γ ≡ δ ⇒ Δ = ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → Related (⟦ γ ⟧ˢ ρ ⇝_) (⟦ δ ⟧ˢ θ ⇝_) (PEREnv Δ)

⊨_≡_ : Context → Context → Set
⊨ Γ ≡ Δ = (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ~ θ ∈ ⟦Ctx⟧ Δ) ×
          (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Δ → ρ ~ θ ∈ ⟦Ctx⟧ Γ)

infix 4 ⊨_
⊨_ : Context → Set
⊨ Γ = Σ[ ρ ∈ Env ] Σ[ x ∈ ℕ ] ↑ Γ ⇝ ρ × ∥ ρ ∥≡ x × ρ ~ ρ ∈ ⟦Ctx⟧ Γ

pattern ctxValid ρ x ↑Γ⇝ρ ∥ρ∥≡x ρ~ρ = ρ , x , ↑Γ⇝ρ , ∥ρ∥≡x , ρ~ρ

-- Type interpretations are unique up to pointwise equivalence of their PERs.
retypeₗ : ∀ {s u ρ θ u′ v w θ′} {A B C : Tm s} → (p : ρ ∣ θ ⊨[ u ] A ≡ B) (q : ρ ∣ θ′ ⊨[ u′ ] A ≡ C) →
  v ~ w ∈ᵣ At.El u (result p) → v ~ w ∈ᵣ At.El u′ (result q)
retypeₗ p q = interpCoherentₗ (pack p) (pack q)

retypeᵣ : ∀ {s u ρ θ u′ v w ρ′} {A B C : Tm s} → (p : ρ ∣ θ ⊨[ u ] A ≡ B) (q : ρ′ ∣ θ ⊨[ u′ ] C ≡ B) →
  v ~ w ∈ᵣ At.El u (result p) → v ~ w ∈ᵣ At.El u′ (result q)
retypeᵣ p q = interpCoherentᵣ (pack p) (pack q)

symTypes : ∀ {s u ρ θ} {A B : Tm s} → ρ ∣ θ ⊨[ u ] A ≡ B → θ ∣ ρ ⊨[ u ] B ≡ A
symTypes {u = u} (related l r p) = related r l (UnivProperties.symTy u p)

raiseAt : u ⊆ u′ → ρ ∣ θ ⊨[ u ] A ≡ B → ρ ∣ θ ⊨[ u′ ] A ≡ B
raiseAt incl (related l r p) = related l r (raiseTypes incl p)

transTypes : ∀ {s u ρ θ ξ} {A B C : Tm s} → ρ ∣ θ ⊨[ u ] A ≡ B → θ ∣ ξ ⊨[ u ] B ≡ C → ρ ∣ ξ ⊨[ u ] A ≡ C
transTypes {u = u} p q with evalCong refl refl (runᵣ p) (runₗ q)
... | refl = related (runₗ p) (runᵣ q) (UnivProperties.transTy u (result p) (result q))

leftTypes : (∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ] A ≡ B) →
  ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ u ] A ≡ A
leftTypes eq env = transTypes (eq env) (symTypes (eq (envTrans (envSym env) env)))

validSym : Γ ⊨ a ≡ b ∷ A → Γ ⊨ b ≡ a ∷ A
validSym (u , Γ⊨a≡b∷A) = u , λ ρ~θ → let
    atType Aθ~Aρ (related ⟦a⟧θ⇝v ⟦b⟧ρ⇝w v~w) = Γ⊨a≡b∷A (envSym ρ~θ)
    w~v = UnivProperties.flipEl u (result Aθ~Aρ) v~w
  in atType (symTypes Aθ~Aρ) (related ⟦b⟧ρ⇝w ⟦a⟧θ⇝v w~v)

-- Use ρ on both sides of the first premise so both runs of b use ρ.
--
--       ⟦ a ⟧ ρ       ⟦ b ⟧ ρ       ⟦ b ⟧ ρ       ⟦ c ⟧ θ
--          ↓             ↓             ↓             ↓
--          v      ~      w      ≡      w′     ~      z
--
-- evalCong gives the middle equality. Before transEl can compose the
-- two relations, retypeₗ moves v ~ w from Aρ~Aρ to Aρ~Aθ.
validTrans : Γ ⊨ a ≡ b ∷ A → Γ ⊨ b ≡ c ∷ A → Γ ⊨ a ≡ c ∷ A
validTrans (u , Γ⊨a≡b∷A) (u′ , Γ⊨b≡c∷A) = u′ , λ ρ~θ → let
    ρ~ρ = envTrans ρ~θ (envSym ρ~θ)
    atType Aρ~Aρ (related ⟦a⟧ρ⇝v ⟦b⟧ρ⇝w v~w) = Γ⊨a≡b∷A ρ~ρ
    atType Aρ~Aθ (related ⟦b⟧ρ⇝w′ ⟦c⟧θ⇝z w′~z) = Γ⊨b≡c∷A ρ~θ
    w≡w′ = evalCong refl refl ⟦b⟧ρ⇝w ⟦b⟧ρ⇝w′
    w~z = ~-convₗ (⟦El⟧ (result Aρ~Aθ)) w≡w′ w′~z
    v~z = UnivProperties.transEl u′ (result Aρ~Aθ) (retypeₗ Aρ~Aρ Aρ~Aθ v~w) w~z
  in atType Aρ~Aθ (related ⟦a⟧ρ⇝v ⟦c⟧θ⇝z v~z)

-- Keep v and w fixed. Write El(p) for the element relation selected by
-- the type evaluations in p.
--
--    El(Aρ~Aθ) ─── retypeₗ ──→ El(Aρ~Bθ) ─── retypeᵣ ──→ El(Bρ~Bθ)
--
-- The middle witness comes from Γ⊨A≡B. It shares its left endpoint
-- with the source and its right endpoint with the target.
validConv : Γ ⊨ a ≡ b ∷ A → Γ ⊨ A ≡ B → Γ ⊨ a ≡ b ∷ B
validConv (u , Γ⊨a≡b∷A) (u′ , Γ⊨A≡B) = u′ , λ ρ~θ → let
    atType Aρ~Aθ (related ⟦a⟧ρ⇝v ⟦b⟧θ⇝w v~w) = Γ⊨a≡b∷A ρ~θ
    Aρ~Bθ = Γ⊨A≡B ρ~θ
    Bρ~Aρ = symTypes (Γ⊨A≡B (envTrans ρ~θ (envSym ρ~θ)))
    Bρ~Bθ = transTypes Bρ~Aρ Aρ~Bθ
    v~w∈B = retypeᵣ Aρ~Bθ Bρ~Bθ (retypeₗ Aρ~Aθ Aρ~Bθ v~w)
  in atType Bρ~Bθ (related ⟦a⟧ρ⇝v ⟦b⟧θ⇝w v~w∈B)

univTypes : ∀ u → ρ ∣ θ ⊨[ lsuc u ] Univ {s} u ≡ Univ u
univTypes (univ i) = related ETmUniv ETmUniv (universeCode i)

asTypes : ∀ {s u′ ρ θ u} {A B : Tm s} → ρ ∣ θ ⊨[ u′ ] A ≡ B ∷ Univ u → ρ ∣ θ ⊨[ u ] A ≡ B
asTypes (atType (related ETmUniv ETmUniv p) (related l r eq)) = related l r (decodeUniv p eq)

asTerms : ∀ {s u ρ θ} {A B : Tm s} → ρ ∣ θ ⊨[ u ] A ≡ B → ρ ∣ θ ⊨[ lsuc u ] A ≡ B ∷ Univ u
asTerms {u = univ i} (related l r eq) = atType (univTypes (univ i)) (related l r eq)

validCtxExt : ⊨ Γ → Γ ⊨ A ≡ A → ⊨ (Γ ◁ A)
validCtxExt (ctxValid ρ x ↑Γ⇝ρ ∥ρ∥≡x ρ~ρ) (u , Γ⊨A) with Γ⊨A ρ~ρ
... | A~A with evalCong refl refl (runₗ A~A) (runᵣ A~A)
...   | refl = let
    varX~varX = Readback.reflectNe u (result A~A) (varNe x)
    ↑Γ◁A⇝ρ′ = ECExt ↑Γ⇝ρ (runₗ A~A) ∥ρ∥≡x
    ρ′~ρ′ = PEREnvExt ρ~ρ (pack A~A) varX~varX
  in ctxValid _ (suc x) ↑Γ◁A⇝ρ′ (ESExt ∥ρ∥≡x) ρ′~ρ′

-- Instantiate validity at the reflected environment ρ on both sides.
-- Each row gives one NbE derivation at depth x.
--
--    a ─── runₗ ──→ v ─── read at T ──→ c
--                   ~                   ║
--    b ─── runᵣ ──→ w ─── read at W′ ──→ c
--
-- The middle column uses the element relation selected by A~A.
-- Readback.readTerm turns that relation into a single raw term c.
complete : ⊨ Γ → Γ ⊨ a ≡ b ∷ A → Σ[ c ∈ Tm _ ] (Γ ⊢ a ∷ A ⇓ c) × (Γ ⊢ b ∷ A ⇓ c)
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
