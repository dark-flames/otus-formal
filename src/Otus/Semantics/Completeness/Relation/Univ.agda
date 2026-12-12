{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Relation.Univ where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Neutral
open import Otus.Semantics.Completeness.Relation.Nat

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
  reflected : n ~ m ∈ Ne → (↑ n ∷ A) ~ (↑ m ∷ B) ∈ᵣ PERNeutral

-- Sig₀ has no η. Neutrals and the constructor form disjoint classes.
data PEREmpty : Rel Value 0ℓ where
  PERNil : VTuple₀ ~ VTuple₀ ∈ᵣ PEREmpty
  PEREmptyNe : n ~ m ∈ Ne → (↑ n ∷ A) ~ (↑ m ∷ B) ∈ᵣ PEREmpty

-- Refl can only inhabit an identity whose endpoints are related on
-- each side. A neutral proof carries no such information about them.
data PERId (R : Rel Value 0ℓ) (a b a′ b′ : Value) : Rel Value 0ℓ where
  PERRefl : a ~ b ∈ᵣ R → a′ ~ b′ ∈ᵣ R → VRefl ~ VRefl ∈ᵣ PERId R a b a′ b′
  PERIdNe : n ~ m ∈ Ne → (↑ n ∷ A) ~ (↑ m ∷ B) ∈ᵣ PERId R a b a′ b′

-- Each universe only refers to interpretations of strictly smaller universes.
-- The domain interpretation indexes the codomain of a dependent function.
module Layer (i : ℕ) (lower : ∀ j → j <′ i → Rel Value 0ℓ) where
  data Types : Rel Value 0ℓ
  El : A ~ B ∈ᵣ Types → Rel Value 0ℓ

  -- data Types : Rel Value 0ℓ
  data Types where
    -- Store the carrier laws for coherence across universe levels.
    -- They are needed before the PER laws of this layer are available.
    PERUnivId : ∀ {a b a′ b′} (dom : A ~ B ∈ᵣ Types) → IsPartialEquivalence (El dom)
      → a ~ a′ ∈ᵣ El dom → b ~ b′ ∈ᵣ El dom
      → VId A a b ~ VId B a′ b′ ∈ᵣ Types
    PERUnivSig₀ : VSig₀ ~ VSig₀ ∈ᵣ Types
    PERUnivSig₁ : A ~ B ∈ᵣ Types → VSig₁ A ~ VSig₁ B ∈ᵣ Types
    PERUnivSigma : (dom : A ~ B ∈ᵣ Types)
      → (cod : ∀ {v w} → v ~ w ∈ᵣ El dom →
          Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ F ⟧⇐ [ w ]ₐ ⇝_) Types)
      → VSigma A E ~ VSigma B F ∈ᵣ Types
    PERUnivNat : VNat ~ VNat ∈ᵣ Types
    PERUnivNe : ∀ {u u′} → n ~ m ∈ Ne → (↑ n ∷ VUniv u) ~ (↑ m ∷ VUniv u′) ∈ᵣ Types
    PERUnivUniv : j <′ i → VUniv (univ j) ~ VUniv (univ j) ∈ᵣ Types
    PERUnivPi : (dom : A ~ B ∈ᵣ Types)
      → (cod : ∀ {v w} → v ~ w ∈ᵣ El dom →
          Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ F ⟧⇐ [ w ]ₐ ⇝_) Types)
      → VPi A E ~ VPi B F ∈ᵣ Types

  -- El : A ~ B ∈ᵣ Types → Rel Value 0ℓ
  El (PERUnivId {a = a} {b} {a′} {b′} dom _ _ _) = PERId (El dom) a b a′ b′
  El PERUnivSig₀ = PEREmpty
  -- Nonempty records are compared by their projections. In the
  -- dependent case the first projections determine the second PER.
  El (PERUnivSig₁ dom) x y =
    Σ[ a ∈ Value ] Σ[ b ∈ Value ] Split x a VTuple₀ × Split y b VTuple₀ × El dom a b
  El (PERUnivSigma dom cod) x y =
    Σ[ a ∈ Value ] Σ[ b ∈ Value ] Σ[ c ∈ Value ] Σ[ d ∈ Value ]
      Split x a c × Split y b d × Σ[ h ∈ El dom a b ] El (Related.result (cod h)) c d
  El PERUnivNat = PERNat
  El (PERUnivNe eq) = PERNeutral
  El (PERUnivUniv {j = j} p) = lower j p
  El (PERUnivPi dom cod) f g = ∀ {v w} (arg : v ~ w ∈ᵣ El dom) →
    Related (App⟨ f ∣ v ⟩⇝_) (App⟨ g ∣ w ⟩⇝_) (El (Related.result (cod arg)))

private
  below : ∀ i j → j <′ i → Rel Value 0ℓ
  below (suc i) .i <′-base = Layer.Types i (below i)
  below (suc i) j (<′-step p) = below i j p

PERUniv : Universe → Rel Value 0ℓ
PERUniv (univ i) = Layer.Types i (below i)

module At (u : Universe) = Layer (Universe.level u) (below (Universe.level u))

below≡ : (p : j <′ i) → below i j p ≡ PERUniv (univ j)
below≡ {i = suc i} <′-base = refl
below≡ {i = suc i} (<′-step p) = below≡ p


private
  -- Ty i relates type values at level i. A witness p for A ~ B ∈ᵣ Ty i
  -- selects the relation El p on their elements.
  Ty : ℕ → Rel Value 0ℓ
  Ty i = PERUniv (univ i)

  El : ∀ {i A B} → A ~ B ∈ᵣ Ty i → Rel Value 0ℓ
  El {i} = At.El (univ i)

open Layer using (PERUnivSig₀; PERUnivSig₁; PERUnivSigma; PERUnivId; PERUnivNat; PERUnivNe; PERUnivPi; PERUnivUniv)
open Related

private
  across : ∀ {R : Rel Value 0ℓ} {a b a′ b′} → IsPartialEquivalence R →
    R a a′ → R b b′ → R a b → R a′ b′
  across laws a~a′ b~b′ a~b = let open IsPartialEquivalence laws
    in trans (sym a~a′) (trans a~b b~b′)

-- A shared endpoint fixes the element relation even if its typing evidence
-- was constructed in a different universe or with a different codomain.
coherentₗ : ∀ {i A B j T v w}
  → (p : A ~ B ∈ᵣ Ty i) (q : A ~ T ∈ᵣ Ty j) → v ~ w ∈ᵣ El p → v ~ w ∈ᵣ El q
coherentᵣ : ∀ {i A B j T v w}
  → (p : A ~ B ∈ᵣ Ty i) (q : T ~ B ∈ᵣ Ty j) → v ~ w ∈ᵣ El p → v ~ w ∈ᵣ El q

coherentₗ′ : ∀ {T U T′ U′}
  → T ≡ T′ → (p : T ~ U ∈ᵣ Ty i) (q : T′ ~ U′ ∈ᵣ Ty j) → v ~ w ∈ᵣ El p → v ~ w ∈ᵣ El q
coherentᵣ′ : ∀ {T U T′ U′}
  → U ≡ U′ → (p : T ~ U ∈ᵣ Ty i) (q : T′ ~ U′ ∈ᵣ Ty j) → v ~ w ∈ᵣ El p → v ~ w ∈ᵣ El q
-- coherentₗ : ∀ {i A B j T v w}
--   → (p : A ~ B ∈ᵣ Ty i) (q : A ~ T ∈ᵣ Ty j) → v ~ w ∈ᵣ El p → v ~ w ∈ᵣ El q
coherentₗ (PERUnivId p _ _ _) (PERUnivId q laws a~a′ b~b′) (PERRefl a~b _) =
  let eq = coherentₗ p q a~b in PERRefl eq (across laws a~a′ b~b′ eq)
coherentₗ (PERUnivId _ _ _ _) (PERUnivId _ _ _ _) (PERIdNe n) = PERIdNe n
coherentₗ PERUnivSig₀ PERUnivSig₀ r = r
coherentₗ (PERUnivSig₁ p) (PERUnivSig₁ q) (a , b , l , r , h) =
  a , b , l , r , coherentₗ p q h
coherentₗ (PERUnivSigma p f) (PERUnivSigma q g) (a , b , c , d , l , r , h , k) = let
    h′ = coherentₗ p q h
    eq = evalClosureCong refl refl (runₗ (f h)) (runₗ (g h′))
  in a , b , c , d , l , r , h′ , coherentₗ′ eq (result (f h)) (result (g h′)) k
coherentₗ PERUnivNat PERUnivNat r = r
coherentₗ (PERUnivNe _) (PERUnivNe _) r = r
coherentₗ (PERUnivUniv p) (PERUnivUniv q) r rewrite below≡ p | below≡ q = r
-- For Π, start at the top left. The caller supplies arguments related
-- by dom′, but f~g expects dom. The results travel the other way.
--
--     v ~ w ∈ᵣ El dom′  ───── coherentₗ ─────→  v ~ w ∈ᵣ El dom
--                                                     │
--                                                     ↓  f~g
--  a ~ b ∈ᵣ El (result fibers′) ←─ coherentₗ′ ─ a ~ b ∈ᵣ El (result fibers)
--
-- The primed transport also takes an equality between the two left
-- endpoints. For coherentᵣ below, the shared endpoint is on the right.
coherentₗ (PERUnivPi dom cod) (PERUnivPi dom′ cod′) f~g v~w′ = let
    v~w = coherentₗ dom′ dom v~w′
    related f∙v⇝a g∙w⇝b a~b = f~g v~w
    fibers = cod v~w
    fibers′ = cod′ v~w′
    -- Both left codomains evaluate the same closure E at v. Determinism
    -- identifies their values so coherentₗ′ can transport a~b.
    E[v]≡E[v]′ = evalClosureCong refl refl (runₗ fibers) (runₗ fibers′)
  in related f∙v⇝a g∙w⇝b (coherentₗ′ E[v]≡E[v]′ (result fibers) (result fibers′) a~b)

-- coherentᵣ : ∀ {i A B j T v w}
--   → (p : A ~ B ∈ᵣ Ty i) (q : T ~ B ∈ᵣ Ty j) → v ~ w ∈ᵣ El p → v ~ w ∈ᵣ El q
coherentᵣ (PERUnivId p _ _ _) (PERUnivId q laws a~a′ b~b′) (PERRefl _ a′~b′) = let
    open IsPartialEquivalence laws
    eq = coherentᵣ p q a′~b′
  in PERRefl (across laws (sym a~a′) (sym b~b′) eq) eq
coherentᵣ (PERUnivId _ _ _ _) (PERUnivId _ _ _ _) (PERIdNe n) = PERIdNe n
coherentᵣ PERUnivSig₀ PERUnivSig₀ r = r
coherentᵣ (PERUnivSig₁ p) (PERUnivSig₁ q) (a , b , l , r , h) =
  a , b , l , r , coherentᵣ p q h
coherentᵣ (PERUnivSigma p f) (PERUnivSigma q g) (a , b , c , d , l , r , h , k) = let
    h′ = coherentᵣ p q h
    eq = evalClosureCong refl refl (runᵣ (f h)) (runᵣ (g h′))
  in a , b , c , d , l , r , h′ , coherentᵣ′ eq (result (f h)) (result (g h′)) k
coherentᵣ PERUnivNat PERUnivNat r = r
coherentᵣ (PERUnivNe _) (PERUnivNe _) r = r
coherentᵣ (PERUnivUniv p) (PERUnivUniv q) r rewrite below≡ p | below≡ q = r
coherentᵣ (PERUnivPi dom cod) (PERUnivPi dom′ cod′) f~g v~w′ = let
    v~w = coherentᵣ dom′ dom v~w′
    related f∙v⇝a g∙w⇝b a~b = f~g v~w
    fibers = cod v~w
    fibers′ = cod′ v~w′
    F[w]≡F[w]′ = evalClosureCong refl refl (runᵣ fibers) (runᵣ fibers′)
  in related f∙v⇝a g∙w⇝b (coherentᵣ′ F[w]≡F[w]′ (result fibers) (result fibers′) a~b)

-- coherentₗ′ : ∀ {T U T′ U′}
--   → T ≡ T′ → (p : T ~ U ∈ᵣ Ty i) (q : T′ ~ U′ ∈ᵣ Ty j) → v ~ w ∈ᵣ El p → v ~ w ∈ᵣ El q
coherentₗ′ refl = coherentₗ

-- coherentᵣ′ : ∀ {T U T′ U′}
--   → U ≡ U′ → (p : T ~ U ∈ᵣ Ty i) (q : T′ ~ U′ ∈ᵣ Ty j) → v ~ w ∈ᵣ El p → v ~ w ∈ᵣ El q
coherentᵣ′ refl = coherentᵣ

private
  codₗ : ∀ {E F G v w z} →
    (p : Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ F ⟧⇐ [ w ]ₐ ⇝_) (Ty i)) →
    (q : Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ G ⟧⇐ [ z ]ₐ ⇝_) (Ty j)) →
    ∀ {a b} → a ~ b ∈ᵣ El (result p) → a ~ b ∈ᵣ El (result q)
  codₗ p q = coherentₗ′ (evalClosureCong refl refl (runₗ p) (runₗ q)) (result p) (result q)

  codᵣ : ∀ {E F G v w z} →
    (p : Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ G ⟧⇐ [ z ]ₐ ⇝_) (Ty i)) →
    (q : Related (⟦ F ⟧⇐ [ w ]ₐ ⇝_) (⟦ G ⟧⇐ [ z ]ₐ ⇝_) (Ty j)) →
    ∀ {a b} → a ~ b ∈ᵣ El (result p) → a ~ b ∈ᵣ El (result q)
  codᵣ p q = coherentᵣ′ (evalClosureCong refl refl (runᵣ p) (runᵣ q)) (result p) (result q)

module Properties (i : ℕ) (lowerPER : ∀ j (p : j <′ i) → IsPartialEquivalence (below i j p)) where
  private
    variable
      x y z : Value

  symEl : (A~B : A ~ B ∈ᵣ Ty i) → x ~ y ∈ᵣ El A~B → y ~ x ∈ᵣ El A~B
  transEl : (A~B : A ~ B ∈ᵣ Ty i) → x ~ y ∈ᵣ El A~B → y ~ z ∈ᵣ El A~B → x ~ z ∈ᵣ El A~B

  -- symEl : (A~B : A ~ B ∈ᵣ Ty i) → x ~ y ∈ᵣ El A~B → y ~ x ∈ᵣ El A~B
  symEl (PERUnivId _ _ _ _) (PERRefl l r) = PERRefl l r
  symEl (PERUnivId _ _ _ _) (PERIdNe eq) = PERIdNe (~-sym Ne eq)
  symEl PERUnivSig₀ PERNil = PERNil
  symEl PERUnivSig₀ (PEREmptyNe n) = PEREmptyNe (~-sym Ne n)
  symEl (PERUnivSig₁ p) (a , b , l , r , h) = b , a , r , l , symEl p h
  symEl (PERUnivSigma p f) (a , b , c , d , l , r , h , k) = let
      rev = symEl p h
      mid = transEl p h rev
      back = symEl (result (f h)) k
    in b , a , d , c , r , l , rev , codᵣ (f mid) (f rev) (codₗ (f h) (f mid) back)
  symEl PERUnivNat = ~-sym ⟦Nat⟧
  symEl (PERUnivNe _) (reflected eq) = reflected (~-sym Ne eq)
  symEl (PERUnivUniv p) = IsPartialEquivalence.sym (lowerPER _ p)
  symEl (PERUnivPi dom cod) f~g v~w = let
      w~v = symEl dom v~w
      v~v = transEl dom v~w w~v
      related f∙w⇝a g∙v⇝b a~b = f~g w~v
      b~a = symEl (result (cod w~v)) a~b
      b~a′ = codᵣ (cod w~v) (cod v~v) b~a
    in related g∙v⇝b f∙w⇝a (codₗ (cod v~v) (cod v~w) b~a′)

  -- transEl : (A~B : A ~ B ∈ᵣ Ty i) → x ~ y ∈ᵣ El A~B → y ~ z ∈ᵣ El A~B → x ~ z ∈ᵣ El A~B
  transEl (PERUnivId _ _ _ _) (PERRefl l r) (PERRefl _ _) = PERRefl l r
  transEl (PERUnivId _ _ _ _) (PERIdNe p) (PERIdNe q) = PERIdNe (~-trans Ne p q)
  transEl PERUnivSig₀ PERNil PERNil = PERNil
  transEl PERUnivSig₀ (PEREmptyNe n) (PEREmptyNe m) = PEREmptyNe (~-trans Ne n m)
  transEl (PERUnivSig₁ p) (a , _ , l , m , h) (_ , b , m′ , r , h′)
    with proj₁ (splitCong refl m m′)
  ... | refl = a , b , l , r , transEl p h h′
  transEl (PERUnivSigma p f) (a , _ , c , _ , l , m , h , k) (_ , b , _ , d , m′ , r , h′ , k′)
    with splitCong refl m m′
  ... | refl , refl = let
      step = transEl p h h′
      tails = transEl (result (f step)) (codₗ (f h) (f step) k) (codᵣ (f h′) (f step) k′)
    in a , b , c , d , l , r , step , tails
  transEl PERUnivNat = ~-trans ⟦Nat⟧
  transEl (PERUnivNe _) (reflected p) (reflected q) = reflected (~-trans Ne p q)
  transEl (PERUnivUniv p) = IsPartialEquivalence.trans (lowerPER _ p)
  transEl (PERUnivPi dom cod) f~g g~h v~w = let
      v~v = transEl dom v~w (symEl dom v~w)
      related f∙v⇝a g∙v⇝b a~b = f~g v~v
      related g∙v⇝b′ h∙w⇝c b′~c = g~h v~w
      -- Both applications compute g at v. Their results must agree to compose
      -- the two element witnesses in the fiber at v~w.
      b≡b′ = appCong refl refl g∙v⇝b g∙v⇝b′
      a~b-in-cod = codₗ (cod v~v) (cod v~w) a~b
      join : ∀ {a b b′ c} → b ≡ b′ → a ~ b ∈ᵣ El (result (cod v~w))
        → b′ ~ c ∈ᵣ El (result (cod v~w)) → a ~ c ∈ᵣ El (result (cod v~w))
      join = λ { refl → transEl (result (cod v~w)) }
    in related f∙v⇝a h∙w⇝c (join b≡b′ a~b-in-cod b′~c)

  lawsEl : (p : A ~ B ∈ᵣ Ty i) → IsPartialEquivalence (El p)
  lawsEl p = record { sym = symEl p ; trans = transEl p }

  symTy : A ~ B ∈ᵣ Ty i → B ~ A ∈ᵣ Ty i
  flipEl : (p : A ~ B ∈ᵣ Ty i) → x ~ y ∈ᵣ El p → y ~ x ∈ᵣ El (symTy p)
  unflipEl : (p : A ~ B ∈ᵣ Ty i) → x ~ y ∈ᵣ El (symTy p) → y ~ x ∈ᵣ El p

  -- symTy : A ~ B ∈ᵣ Ty i → B ~ A ∈ᵣ Ty i
  symTy (PERUnivId dom _ a b) =
    PERUnivId (symTy dom) (lawsEl (symTy dom)) (flipEl dom a) (flipEl dom b)
  symTy PERUnivSig₀ = PERUnivSig₀
  symTy (PERUnivSig₁ p) = PERUnivSig₁ (symTy p)
  symTy (PERUnivSigma p f) = PERUnivSigma (symTy p) λ r → let s = f (unflipEl p r)
    in related (runᵣ s) (runₗ s) (symTy (result s))
  symTy PERUnivNat = PERUnivNat
  symTy (PERUnivNe eq) = PERUnivNe (~-sym Ne eq)
  symTy (PERUnivUniv p) = PERUnivUniv p
  symTy (PERUnivPi dom cod) = PERUnivPi (symTy dom) λ r → let fibers = cod (unflipEl dom r)
    in related (runᵣ fibers) (runₗ fibers) (symTy (result fibers))

  -- flipEl : (p : A ~ B ∈ᵣ Ty i) → x ~ y ∈ᵣ El p → y ~ x ∈ᵣ El (symTy p)
  flipEl (PERUnivId dom _ _ _) (PERRefl l r) =
    PERRefl (flipEl dom (symEl dom r)) (flipEl dom (symEl dom l))
  flipEl (PERUnivId _ _ _ _) (PERIdNe n) = PERIdNe (~-sym Ne n)
  flipEl PERUnivSig₀ = symEl PERUnivSig₀
  flipEl (PERUnivSig₁ p) (a , b , l , r , h) = b , a , r , l , flipEl p h
  flipEl (PERUnivSigma p f) (a , b , c , d , l , r , h , k) = let
      rev = flipEl p h
      step = unflipEl p rev
    in b , a , d , c , r , l , rev , flipEl (result (f step)) (codₗ (f h) (f step) k)
  flipEl PERUnivNat = symEl PERUnivNat
  flipEl (PERUnivNe eq) (reflected r) = reflected (~-sym Ne r)
  flipEl (PERUnivUniv p) = IsPartialEquivalence.sym (lowerPER _ p)
  flipEl (PERUnivPi dom cod) f r = let
      s = unflipEl dom r
      app = f s
    in related (runᵣ app) (runₗ app) (flipEl (result (cod s)) (result app))

  -- unflipEl : (p : A ~ B ∈ᵣ Ty i) → x ~ y ∈ᵣ El (symTy p) → y ~ x ∈ᵣ El p
  unflipEl (PERUnivId dom _ _ _) (PERRefl r l) =
    PERRefl (symEl dom (unflipEl dom l)) (symEl dom (unflipEl dom r))
  unflipEl (PERUnivId _ _ _ _) (PERIdNe n) = PERIdNe (~-sym Ne n)
  unflipEl PERUnivSig₀ = symEl PERUnivSig₀
  unflipEl (PERUnivSig₁ p) (a , b , l , r , h) = b , a , r , l , unflipEl p h
  unflipEl (PERUnivSigma p f) (a , b , c , d , l , r , h , k) = let
      rev = unflipEl p h
    in b , a , d , c , r , l , rev , unflipEl (result (f rev)) k
  unflipEl PERUnivNat = symEl PERUnivNat
  unflipEl (PERUnivNe eq) (reflected r) = reflected (~-sym Ne r)
  unflipEl (PERUnivUniv p) = IsPartialEquivalence.sym (lowerPER _ p)
  unflipEl (PERUnivPi dom cod) f r = let
      s = flipEl dom r
      app = f s
      fibers = cod (unflipEl dom s)
      rel = unflipEl (result fibers) (result app)
    in related (runᵣ app) (runₗ app) (codₗ fibers (cod r) rel)

  transTy : A ~ B ∈ᵣ Ty i → B ~ T ∈ᵣ Ty i → A ~ T ∈ᵣ Ty i
  transTy′ : ∀ {B′} → B ≡ B′ → A ~ B ∈ᵣ Ty i → B′ ~ T ∈ᵣ Ty i → A ~ T ∈ᵣ Ty i

  -- transTy : A ~ B ∈ᵣ Ty i → B ~ T ∈ᵣ Ty i → A ~ T ∈ᵣ Ty i
  transTy (PERUnivId p _ a b) (PERUnivId q _ a′ b′) = let
      r = transTy p q
    in PERUnivId r (lawsEl r) (transEl r (coherentₗ p r a) (coherentᵣ q r a′))
                               (transEl r (coherentₗ p r b) (coherentᵣ q r b′))
  transTy PERUnivSig₀ PERUnivSig₀ = PERUnivSig₀
  transTy (PERUnivSig₁ p) (PERUnivSig₁ q) = PERUnivSig₁ (transTy p q)
  transTy (PERUnivSigma dom cod) (PERUnivSigma dom′ cod′) = let
      domain = transTy dom dom′
    in PERUnivSigma domain λ r → let
      d = coherentₗ domain dom r
      fibers = cod (transEl dom d (symEl dom d))
      fibers′ = cod′ (coherentᵣ domain dom′ r)
      eq = evalClosureCong refl refl (runᵣ fibers) (runₗ fibers′)
    in related (runₗ fibers) (runᵣ fibers′) (transTy′ eq (result fibers) (result fibers′))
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

  -- transTy′ : ∀ {B′} → B ≡ B′ → A ~ B ∈ᵣ Ty i → B′ ~ T ∈ᵣ Ty i → A ~ T ∈ᵣ Ty i
  transTy′ refl = transTy

private
  belowPER : ∀ i j (p : j <′ i) → IsPartialEquivalence (below i j p)
  belowPER (suc i) .i <′-base = record
    { sym = Properties.symTy i (belowPER i)
    ; trans = Properties.transTy i (belowPER i)
    }
  belowPER (suc i) j (<′-step p) = belowPER i j p

module UnivProperties (u : Universe) = Properties (Universe.level u) (belowPER (Universe.level u))

⟦Univ⟧ : Universe → PER Value 0ℓ
⟦Univ⟧ u = record { rel = PERUniv u ; isPER = record
  { sym = UnivProperties.symTy u ; trans = UnivProperties.transTy u } }

⟦El⟧ : {u : Universe} → A ~ B ∈ᵣ PERUniv u → PER Value 0ℓ
⟦El⟧ {u = u} p = record { rel = At.El u p ; isPER = record
  { sym = UnivProperties.symEl u p ; trans = UnivProperties.transEl u p } }

idCode : ∀ {u A B a a′ b b′} (p : A ~ B ∈ ⟦Univ⟧ u) →
  a ~ a′ ∈ ⟦El⟧ p → b ~ b′ ∈ ⟦El⟧ p → VId A a b ~ VId B a′ b′ ∈ ⟦Univ⟧ u
idCode {u} p = PERUnivId p (UnivProperties.lawsEl u p)

-- Cumulativity embeds type codes while preserving their element relation.
liftTypes : ∀ {i A B} → A ~ B ∈ᵣ Ty i → A ~ B ∈ᵣ Ty (suc i)
liftTypes (PERUnivId dom _ a b) = let larger = liftTypes dom
  in idCode larger (coherentₗ dom larger a) (coherentₗ dom larger b)
liftTypes PERUnivSig₀ = PERUnivSig₀
liftTypes (PERUnivSig₁ p) = PERUnivSig₁ (liftTypes p)
liftTypes (PERUnivSigma dom cod) = let larger = liftTypes dom
  in PERUnivSigma larger λ r → let fibers = cod (coherentₗ larger dom r)
    in related (runₗ fibers) (runᵣ fibers) (liftTypes (result fibers))
liftTypes PERUnivNat = PERUnivNat
liftTypes (PERUnivNe p) = PERUnivNe p
liftTypes (PERUnivUniv p) = PERUnivUniv (<′-step p)
liftTypes (PERUnivPi dom cod) = let larger = liftTypes dom
  in PERUnivPi larger λ r → let fibers = cod (coherentₗ larger dom r)
    in related (runₗ fibers) (runᵣ fibers) (liftTypes (result fibers))

raiseTypes : (i⊆j : univ i ⊆ univ j) → A ~ B ∈ᵣ Ty i → A ~ B ∈ᵣ Ty j
raiseTypes {i = i} {j} i⊆j p = tyConv (m∸n+n≡m i⊆j) (iter (j ∸ i) p)
  where
    iter : ∀ {i A B} n → A ~ B ∈ᵣ Ty i → A ~ B ∈ᵣ Ty (n + i)
    iter zero q = q
    iter (suc n) q = liftTypes (iter n q)

    tyConv : ∀ {i j A B} → i ≡ j → A ~ B ∈ᵣ Ty i → A ~ B ∈ᵣ Ty j
    tyConv refl q = q

-- Here <′-base witnesses i <′ suc i.
U-in-U : ∀ i → VUniv (univ i) ~ VUniv (univ i) ∈ᵣ Ty (suc i)
U-in-U i = PERUnivUniv <′-base

decodeUniv : ∀ {i j B v w} → (p : VUniv (univ j) ~ B ∈ᵣ Ty i) → v ~ w ∈ᵣ El p → v ~ w ∈ᵣ Ty j
decodeUniv (PERUnivUniv p) r rewrite below≡ p = r

encodeUniv : ∀ {i j B v w} → (p : VUniv (univ j) ~ B ∈ᵣ Ty i) → v ~ w ∈ᵣ Ty j → v ~ w ∈ᵣ El p
encodeUniv (PERUnivUniv p) r rewrite below≡ p = r

-- A type judgment hides its universe, just as the syntactic judgment does.
record TypeEq (A B : Value) : Set where
  constructor typeEq
  field
    level : Universe
    code : A ~ B ∈ᵣ PERUniv level

elements : A ~ B ∈ᵣ TypeEq → PER Value 0ℓ
elements (typeEq u p) = ⟦El⟧ {u = u} p

typeSym : A ~ B ∈ᵣ TypeEq → B ~ A ∈ᵣ TypeEq
typeSym (typeEq u p) = typeEq u (UnivProperties.symTy u p)

typeTrans : A ~ B ∈ᵣ TypeEq → B ~ T ∈ᵣ TypeEq → A ~ T ∈ᵣ TypeEq
typeTrans (typeEq u p) (typeEq v q) =
  typeEq (u ⊔ᵤ v) (UnivProperties.transTy (u ⊔ᵤ v) (raiseTypes u₁⊆u₁⊔u₂ p) (raiseTypes u₂⊆u₁⊔u₂ q))

elemCoherentₗ : (p : A ~ B ∈ᵣ TypeEq) (q : A ~ T ∈ᵣ TypeEq) → v ~ w ∈ elements p → v ~ w ∈ elements q
elemCoherentₗ (typeEq u p) (typeEq u′ q) = coherentₗ p q

elemCoherentᵣ : (p : A ~ B ∈ᵣ TypeEq) (q : T ~ B ∈ᵣ TypeEq) → v ~ w ∈ elements p → v ~ w ∈ elements q
elemCoherentᵣ (typeEq u p) (typeEq u′ q) = coherentᵣ p q

elemFlip : (p : A ~ B ∈ᵣ TypeEq) → v ~ w ∈ elements p → w ~ v ∈ elements (typeSym p)
elemFlip (typeEq u p) = UnivProperties.flipEl u p
