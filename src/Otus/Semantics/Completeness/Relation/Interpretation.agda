{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Relation.Interpretation where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Completeness.Relation.PER
open import Otus.Semantics.Completeness.Relation.Neutral
open import Otus.Semantics.Completeness.Relation.Normal
open import Otus.Semantics.Completeness.Relation.Nat
open import Otus.Semantics.Completeness.Relation.Univ

open Product
open PropositionalEq
open Related
open Layer using (PERUnivSig₀; PERUnivSig₁; PERUnivSigma; PERUnivId; PERUnivNat; PERUnivNe; PERUnivUniv; PERUnivPi)

private
  variable
    i j : ℕ
    T U t u : Value
    n m : Neutral

TypeReadback : Value → Value → Set
TypeReadback T U = ∀ x → Σ[ A ∈ Type ] ⌈ T ⌉ᵗʸ x ≡ᵣ A × ⌈ U ⌉ᵗʸ x ≡ᵣ A

private
  natReadback : t ~ u ∈ ⟦Nat⟧ → (↓ t ∷ VNat) ~ (↓ u ∷ VNat) ∈ Nf
  natReadback PERZero x = Zero , RbZero , RbZero
  natReadback (PERSuc p) x = let a , l , r = natReadback p x in Succ a , RbSucc l , RbSucc r
  natReadback (PERNatRefl p) x = let a , l , r = p x in a , RbNNat l , RbNNat r

fstNe : n ~ m ∈ Ne → NFst n ~ NFst m ∈ Ne
fstNe eq x = let a , l , r = eq x in Fst a , RbNFst l , RbNFst r

sndNe : n ~ m ∈ Ne → NSnd n ~ NSnd m ∈ Ne
sndNe eq x = let a , l , r = eq x in Snd a , RbNSnd l , RbNSnd r

module Compatibility (i : ℕ)
  (smaller : ∀ {j T U} → j <′ i → T ~ U ∈ᵣ PERUniv (univ j) → T ~ U ∈ᵣ TypeReadback) where

  readType : (p : T ~ U ∈ᵣ PERUniv (univ i)) → T ~ U ∈ᵣ TypeReadback
  reflectNe : (p : T ~ U ∈ᵣ PERUniv (univ i)) → n ~ m ∈ Ne →
    (↑ n ∷ T) ~ (↑ m ∷ U) ∈ᵣ At.El (univ i) p
  readTerm : (p : T ~ U ∈ᵣ PERUniv (univ i)) → t ~ u ∈ᵣ At.El (univ i) p → (↓ t ∷ T) ~ (↓ u ∷ U) ∈ Nf

  -- readType : (p : T ~ U ∈ᵣ PERUniv (univ i)) → T ~ U ∈ᵣ TypeReadback
  readType (PERUnivId dom _ a b) x = let
      A , Aₗ , Aᵣ = readType dom x
      l , lₗ , lᵣ = readTerm dom a x
      r , rₗ , rᵣ = readTerm dom b x
    in Id A l r , RbId Aₗ lₗ rₗ , RbId Aᵣ lᵣ rᵣ
  readType PERUnivSig₀ x = Sig₀ , RbSig₀ , RbSig₀
  readType (PERUnivSig₁ p) x = let A , l , r = readType p x in Sig₁ A , RbSig₁ l , RbSig₁ r
  readType (PERUnivSigma dom cod) x = let
      fibers = cod (reflectNe dom (varNe x))
      A , l , r = readType dom x
      B , l′ , r′ = readType (result fibers) (suc x)
    in Sigma A B , RbSigma l (runₗ fibers) l′ , RbSigma r (runᵣ fibers) r′
  readType PERUnivNat x = Nat , RbNat , RbNat
  readType (PERUnivNe p) x = let a , l , r = p x in a , RbNTy l , RbNTy r
  readType (PERUnivUniv p) x = _ , RbUniv , RbUniv
  -- Level x is fresh on both sides. Read the two codomains at that variable
  -- one binder deeper, so the resulting Pi types share a body.
  readType (PERUnivPi dom cod) x = let
      fresh = reflectNe dom (varNe x)
      fibers = cod fresh
      A , l , r = readType dom x
      B , l′ , r′ = readType (result fibers) (suc x)
    in Pi A B , RbPi l (runₗ fibers) l′ , RbPi r (runᵣ fibers) r′

  -- reflectNe : (p : T ~ U ∈ᵣ PERUniv (univ i)) → n ~ m ∈ Ne →
  --   (↑ n ∷ T) ~ (↑ m ∷ U) ∈ᵣ At.El (univ i) p
  reflectNe (PERUnivId _ _ _ _) eq = PERIdNe eq
  reflectNe PERUnivSig₀ n = PEREmptyNe n
  reflectNe (PERUnivSig₁ p) n = _ , _ , ESingleN , ESingleN , reflectNe p (fstNe n)
  reflectNe (PERUnivSigma dom cod) n = let
      h = reflectNe dom (fstNe n)
      fibers = cod h
      k = reflectNe (result fibers) (sndNe n)
    in _ , _ , _ , _ , EPairN (runₗ fibers) , EPairN (runᵣ fibers) , h , k
  reflectNe PERUnivNat eq = PERNatRefl eq
  reflectNe (PERUnivNe p) eq = reflected eq
  reflectNe (PERUnivUniv p) eq rewrite below≡ p = PERUnivNe eq
  reflectNe (PERUnivPi dom cod) eq arg = let
      fibers = cod arg
      appNe = λ x → let f , l , r = eq x
                        a , l′ , r′ = readTerm dom arg x
                    in f ∙ a , RbNApp l l′ , RbNApp r r′
    in related (EAppN (runₗ fibers)) (EAppN (runᵣ fibers)) (reflectNe (result fibers) appNe)

  -- readTerm : (p : T ~ U ∈ᵣ PERUniv (univ i)) → t ~ u ∈ᵣ At.El (univ i) p → (↓ t ∷ T) ~ (↓ u ∷ U) ∈ Nf
  readTerm (PERUnivId _ _ _ _) (PERRefl _ _) x = Refl , RbRefl , RbRefl
  readTerm (PERUnivId _ _ _ _) (PERIdNe n) x = let a , l , r = n x in a , RbNId l , RbNId r
  readTerm PERUnivSig₀ PERNil x = Tuple₀ , RbTuple₀ , RbTuple₀
  readTerm PERUnivSig₀ (PEREmptyNe n) x = let a , l , r = n x in a , RbN₀ l , RbN₀ r
  readTerm (PERUnivSig₁ dom) (_ , _ , l , r , h) x = let a , u , v = readTerm dom h x
    in Tuple₁ a , RbTuple₁ l u , RbTuple₁ r v
  readTerm (PERUnivSigma dom cod) (_ , _ , _ , _ , l , r , h , k) x = let
      fibers = cod h
      a , u , v = readTerm dom h x
      b , u′ , v′ = readTerm (result fibers) k x
    in Pair a b , RbPair l (runₗ fibers) u u′ , RbPair r (runᵣ fibers) v v′
  readTerm PERUnivNat = natReadback
  readTerm (PERUnivNe _) (reflected p) x = let a , l , r = p x in a , RbNe l , RbNe r
  -- Elements of this universe are types at the smaller level witnessed by p.
  readTerm (PERUnivUniv p) eq x = let a , l , r = smaller p (decodeUniv (PERUnivUniv p) eq) x
    in a , RbTy l , RbTy r
  -- Apply both functions to the same fresh neutral and read the results
  -- at the instantiated codomain. RbLam closes that body on each side.
  readTerm (PERUnivPi dom cod) f x = let
      fresh = reflectNe dom (varNe x)
      fibers = cod fresh
      app = f fresh
      a , l , r = readTerm (result fibers) (result app) (suc x)
    in Lam a , RbLam (runₗ app) (runₗ fibers) l , RbLam (runᵣ app) (runᵣ fibers) r

private
  smaller : ∀ i {j T U} → j <′ i → T ~ U ∈ᵣ PERUniv (univ j) → T ~ U ∈ᵣ TypeReadback
  smaller (suc i) <′-base = Compatibility.readType i (smaller i)
  smaller (suc i) (<′-step p) = smaller i p

module Readback (u : Universe) = Compatibility (Universe.level u) (smaller (Universe.level u))
