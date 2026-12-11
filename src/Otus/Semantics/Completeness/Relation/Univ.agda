{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Relation.Univ where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Neutral
open import Otus.Semantics.Completeness.Relation.Nat
open import Data.Nat.Base using (_<′_; <′-base; <′-step)

open Relation
open Level using (0ℓ)
open Product
open PropositionalEq

private
  variable
    i j : ℕ
    A B T U f g v w : Value
    n m : Neutral
    E F : Closure

data PERNeutral : Rel Value 0ℓ where
  reflected : n ~ m ∈ Ne → PERNeutral (↑ n ∷ A) (↑ m ∷ B)

-- Each universe only refers to interpretations of strictly smaller universes.
-- The domain interpretation indexes the codomain of a dependent function.
module Layer (i : ℕ) (lower : ∀ j → j <′ i → Rel Value 0ℓ) where
  data Types : Rel Value 0ℓ
  El : Types A B → Rel Value 0ℓ

  data Types where
    PERUnivNat : Types VNat VNat
    PERUnivNe : ∀ {u u′} → n ~ m ∈ Ne → Types (↑ n ∷ VUniv u) (↑ m ∷ VUniv u′)
    PERUnivUniv : (p : j <′ i) → Types (VUniv (univ j)) (VUniv (univ j))
    PERUnivPi : (dom : Types A B)
      → (cod : ∀ {v w} → El dom v w →
          Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ F ⟧⇐ [ w ]ₐ ⇝_) Types)
      → Types (VPi A E) (VPi B F)

  El PERUnivNat = PERNat
  El (PERUnivNe eq) = PERNeutral
  El (PERUnivUniv {j = j} p) = lower j p
  El (PERUnivPi dom cod) f g = ∀ {v w} (arg : El dom v w) →
    Related (App⟨ f ∣ v ⟩⇝_) (App⟨ g ∣ w ⟩⇝_) (El (Related.result (cod arg)))

private
  below : ∀ i j → j <′ i → Rel Value 0ℓ
  below zero j ()
  below (suc i) .i <′-base = Layer.Types i (below i)
  below (suc i) j (<′-step p) = below i j p

PERUniv : Universe → Rel Value 0ℓ
PERUniv (univ i) = Layer.Types i (below i)

module At (u : Universe) = Layer (Universe.level u) (below (Universe.level u))

below≡ : (p : j <′ i) → below i j p ≡ PERUniv (univ j)
below≡ {i = suc i} <′-base = refl
below≡ {i = suc i} (<′-step p) = below≡ p


private
  Ty : ℕ → Rel Value 0ℓ
  Ty i = PERUniv (univ i)

  El : Ty i A B → Rel Value 0ℓ
  El {i} = At.El (univ i)

open Layer using (PERUnivNat; PERUnivNe; PERUnivPi; PERUnivUniv)
open Related

-- A shared endpoint fixes the element relation even if its typing evidence
-- was constructed in a different universe or with a different codomain.
coherentₗ : (p : Ty i A B) (q : Ty j A T) → El p v w → El q v w
coherentᵣ : (p : Ty i A B) (q : Ty j T B) → El p v w → El q v w

coherentₗ′ : ∀ {T U T′ U′} → T ≡ T′ → (p : Ty i T U) (q : Ty j T′ U′) → El p v w → El q v w
coherentᵣ′ : ∀ {T U T′ U′} → U ≡ U′ → (p : Ty i T U) (q : Ty j T′ U′) → El p v w → El q v w
coherentₗ PERUnivNat PERUnivNat r = r
coherentₗ (PERUnivNe _) (PERUnivNe _) r = r
coherentₗ (PERUnivUniv p) (PERUnivUniv q) r rewrite below≡ p | below≡ q = r
coherentₗ (PERUnivPi dom cod) (PERUnivPi dom′ cod′) f arg = let
    arg′ = coherentₗ dom′ dom arg
    app = f arg′
    eq = evalClosureCong refl refl (runₗ (cod arg′)) (runₗ (cod′ arg))
  in related (runₗ app) (runᵣ app) (coherentₗ′ eq (result (cod arg′)) (result (cod′ arg)) (result app))

coherentᵣ PERUnivNat PERUnivNat r = r
coherentᵣ (PERUnivNe _) (PERUnivNe _) r = r
coherentᵣ (PERUnivUniv p) (PERUnivUniv q) r rewrite below≡ p | below≡ q = r
coherentᵣ (PERUnivPi dom cod) (PERUnivPi dom′ cod′) f arg = let
    arg′ = coherentᵣ dom′ dom arg
    app = f arg′
    eq = evalClosureCong refl refl (runᵣ (cod arg′)) (runᵣ (cod′ arg))
  in related (runₗ app) (runᵣ app) (coherentᵣ′ eq (result (cod arg′)) (result (cod′ arg)) (result app))

coherentₗ′ refl = coherentₗ

coherentᵣ′ refl = coherentᵣ

private
  codₗ : ∀ {E F G v w z} →
    (p : Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ F ⟧⇐ [ w ]ₐ ⇝_) (Ty i)) →
    (q : Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ G ⟧⇐ [ z ]ₐ ⇝_) (Ty j)) →
    ∀ {a b} → El (result p) a b → El (result q) a b
  codₗ p q = coherentₗ′ (evalClosureCong refl refl (runₗ p) (runₗ q)) (result p) (result q)

  codᵣ : ∀ {E F G v w z} →
    (p : Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ G ⟧⇐ [ z ]ₐ ⇝_) (Ty i)) →
    (q : Related (⟦ F ⟧⇐ [ w ]ₐ ⇝_) (⟦ G ⟧⇐ [ z ]ₐ ⇝_) (Ty j)) →
    ∀ {a b} → El (result p) a b → El (result q) a b
  codᵣ p q = coherentᵣ′ (evalClosureCong refl refl (runᵣ p) (runᵣ q)) (result p) (result q)

module Properties (i : ℕ) (lowerPER : ∀ j (p : j <′ i) → IsPartialEquivalence (below i j p)) where
  private
    variable
      x y z : Value

  symEl : (p : Ty i A B) → El p x y → El p y x
  transEl : (p : Ty i A B) → El p x y → El p y z → El p x z

  symEl PERUnivNat = ~-sym ⟦Nat⟧
  symEl (PERUnivNe _) (reflected eq) = reflected (~-sym Ne eq)
  symEl (PERUnivUniv p) = IsPartialEquivalence.sym (lowerPER _ p)
  symEl (PERUnivPi dom cod) f r = let
      s = symEl dom r
      rr = transEl dom r s
      app = f s
      rel = symEl (result (cod s)) (result app)
    in related (runᵣ app) (runₗ app) (codₗ (cod rr) (cod r) (codᵣ (cod s) (cod rr) rel))

  transEl PERUnivNat = ~-trans ⟦Nat⟧
  transEl (PERUnivNe _) (reflected p) (reflected q) = reflected (~-trans Ne p q)
  transEl (PERUnivUniv p) = IsPartialEquivalence.trans (lowerPER _ p)
  transEl (PERUnivPi dom cod) f g r = let
      rr = transEl dom r (symEl dom r)
      l = f rr
      h = g r
      p = codₗ (cod rr) (cod r) (result l)
      align : ∀ {a b c d} → b ≡ c → El (result (cod r)) a b → El (result (cod r)) c d → El (result (cod r)) a d
      align = λ { refl → transEl (result (cod r)) }
    in related (runₗ l) (runᵣ h) (align (appCong refl refl (runᵣ l) (runₗ h)) p (result h))

  symTy : Ty i A B → Ty i B A
  flipEl : (p : Ty i A B) → El p x y → El (symTy p) y x
  unflipEl : (p : Ty i A B) → El (symTy p) x y → El p y x

  symTy PERUnivNat = PERUnivNat
  symTy (PERUnivNe eq) = PERUnivNe (~-sym Ne eq)
  symTy (PERUnivUniv p) = PERUnivUniv p
  symTy (PERUnivPi dom cod) = PERUnivPi (symTy dom) λ r → let fibers = cod (unflipEl dom r)
    in related (runᵣ fibers) (runₗ fibers) (symTy (result fibers))

  flipEl PERUnivNat = symEl PERUnivNat
  flipEl (PERUnivNe eq) (reflected r) = reflected (~-sym Ne r)
  flipEl (PERUnivUniv p) = IsPartialEquivalence.sym (lowerPER _ p)
  flipEl (PERUnivPi dom cod) f r = let
      s = unflipEl dom r
      app = f s
    in related (runᵣ app) (runₗ app) (flipEl (result (cod s)) (result app))

  unflipEl PERUnivNat = symEl PERUnivNat
  unflipEl (PERUnivNe eq) (reflected r) = reflected (~-sym Ne r)
  unflipEl (PERUnivUniv p) = IsPartialEquivalence.sym (lowerPER _ p)
  unflipEl (PERUnivPi dom cod) f r = let
      s = flipEl dom r
      app = f s
      fibers = cod (unflipEl dom s)
      rel = unflipEl (result fibers) (result app)
    in related (runᵣ app) (runₗ app) (codₗ fibers (cod r) rel)

  transTy : Ty i A B → Ty i B T → Ty i A T
  transTy′ : ∀ {B′} → B ≡ B′ → Ty i A B → Ty i B′ T → Ty i A T

  transTy PERUnivNat PERUnivNat = PERUnivNat
  transTy (PERUnivNe p) (PERUnivNe q) = PERUnivNe (~-trans Ne p q)
  transTy (PERUnivUniv p) (PERUnivUniv q) = PERUnivUniv p
  transTy (PERUnivPi dom cod) (PERUnivPi dom′ cod′) = let
      domain = transTy dom dom′
    in PERUnivPi domain λ r → let
      d = coherentₗ domain dom r
      fibers = cod (transEl dom d (symEl dom d))
      fibers′ = cod′ (coherentᵣ domain dom′ r)
      eq = evalClosureCong refl refl (runᵣ fibers) (runₗ fibers′)
    in related (runₗ fibers) (runᵣ fibers′) (transTy′ eq (result fibers) (result fibers′))

  transTy′ refl = transTy

private
  belowPER : ∀ i j (p : j <′ i) → IsPartialEquivalence (below i j p)
  belowPER zero j ()
  belowPER (suc i) .i <′-base = record
    { sym = Properties.symTy i (belowPER i)
    ; trans = Properties.transTy i (belowPER i)
    }
  belowPER (suc i) j (<′-step p) = belowPER i j p

module UnivProperties (u : Universe) = Properties (Universe.level u) (belowPER (Universe.level u))

⟦Univ⟧ : Universe → PER Value 0ℓ
⟦Univ⟧ u = record { rel = PERUniv u ; isPER = record
  { sym = UnivProperties.symTy u ; trans = UnivProperties.transTy u } }

⟦El⟧ : {u : Universe} → PERUniv u A B → PER Value 0ℓ
⟦El⟧ {u = u} p = record { rel = At.El u p ; isPER = record
  { sym = UnivProperties.symEl u p ; trans = UnivProperties.transEl u p } }

-- Cumulativity embeds type codes while preserving their element relation.
liftTypes : Ty i A B → Ty (suc i) A B
liftTypes PERUnivNat = PERUnivNat
liftTypes (PERUnivNe p) = PERUnivNe p
liftTypes (PERUnivUniv p) = PERUnivUniv (<′-step p)
liftTypes (PERUnivPi dom cod) = let larger = liftTypes dom
  in PERUnivPi larger λ r → let fibers = cod (coherentₗ larger dom r)
    in related (runₗ fibers) (runᵣ fibers) (liftTypes (result fibers))

raiseTypes : (i⊆j : univ i ⊆ univ j) → Ty i A B → Ty j A B
raiseTypes {i = i} {j} i⊆j p = tyConv (m∸n+n≡m i⊆j) (iter (j ∸ i) p)
  where
    iter : ∀ {i A B} n → Ty i A B → Ty (n + i) A B
    iter zero q = q
    iter (suc n) q = liftTypes (iter n q)

    tyConv : ∀ {i j A B} → i ≡ j → Ty i A B → Ty j A B
    tyConv refl q = q

U-in-U : ∀ i → Ty (suc i) (VUniv (univ i)) (VUniv (univ i))
U-in-U i = PERUnivUniv <′-base

decodeUniv : (p : Ty i (VUniv (univ j)) B) → El p v w → Ty j v w
decodeUniv (PERUnivUniv p) r rewrite below≡ p = r

encodeUniv : (p : Ty i (VUniv (univ j)) B) → Ty j v w → El p v w
encodeUniv (PERUnivUniv p) r rewrite below≡ p = r

-- A type judgment hides its universe, just as the syntactic judgment does.
record TypeEq (A B : Value) : Set where
  constructor typeEq
  field
    level : Universe
    code : PERUniv level A B

elements : TypeEq A B → PER Value 0ℓ
elements (typeEq u p) = ⟦El⟧ {u = u} p

typeSym : TypeEq A B → TypeEq B A
typeSym (typeEq u p) = typeEq u (UnivProperties.symTy u p)

typeTrans : TypeEq A B → TypeEq B T → TypeEq A T
typeTrans (typeEq u p) (typeEq v q) =
  typeEq (u ⊔ᵤ v) (UnivProperties.transTy (u ⊔ᵤ v) (raiseTypes u₁⊆u₁⊔u₂ p) (raiseTypes u₂⊆u₁⊔u₂ q))

elemCoherentₗ : (p : TypeEq A B) (q : TypeEq A T) → v ~ w ∈ elements p → v ~ w ∈ elements q
elemCoherentₗ (typeEq u p) (typeEq u′ q) = coherentₗ p q

elemCoherentᵣ : (p : TypeEq A B) (q : TypeEq T B) → v ~ w ∈ elements p → v ~ w ∈ elements q
elemCoherentᵣ (typeEq u p) (typeEq u′ q) = coherentᵣ p q

elemFlip : (p : TypeEq A B) → v ~ w ∈ elements p → w ~ v ∈ elements (typeSym p)
elemFlip (typeEq u p) = UnivProperties.flipEl u p
