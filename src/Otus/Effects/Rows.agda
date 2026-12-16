{-# OPTIONS --without-K --safe #-}
module Otus.Effects.Rows where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Effects.Signature
open Product
open Empty
open Finite using (_≟_; yes; no)
open PropositionalEq using (_≡_; refl)

-- Keep all occurrences of one key until compatibility is proved.
-- Membership is raw syntax, independent of any conversion judgment.
data Slice : Set where
  nil : Slice
  single : Substitution → Slice
  _∪_ : Slice → Slice → Slice

data Occ (p : Substitution) : Slice → Set where
  one : Occ p (single p)
  lhs : ∀ {a b} → Occ p a → Occ p (a ∪ b)
  rhs : ∀ {a b} → Occ p b → Occ p (a ∪ b)

private variable
  Γ Δ : Context
  p q σ τ : Substitution
  a : Slice
  u : Universe

under : Slice → Substitution → Slice
under nil _ = nil
under (single p) σ = single (p ∘ σ)
under (a ∪ b) σ = under a σ ∪ under b σ

push : Occ p a → Occ (p ∘ σ) (under a σ)
push one = one
push (lhs h) = lhs (push h)
push (rhs h) = rhs (push h)

pull : Occ q (under a σ) → Σ[ p ∈ Substitution ] Occ p a × (q ≡ p ∘ σ)
pull {a = single p} one = p , one , refl
pull {a = a ∪ b} (lhs h) with pull {a = a} h
... | p , k , refl = p , lhs k , refl
pull {a = a ∪ b} (rhs h) with pull {a = b} h
... | p , k , refl = p , rhs k , refl

module Rows {n} (S : Signature n) where
  open Table S public

  Row : Set
  Row = EffectId → Slice

  ∅ : Row
  ∅ i = nil

  atom : EffectId → Substitution → Row
  atom i p j with j ≟ i
  ... | yes _ = single p
  ... | no _ = nil

  _⊔_ : Row → Row → Row
  (r ⊔ s) i = r i ∪ s i

  _[_]ʳ : Row → Substitution → Row
  (r [ σ ]ʳ) i = under (r i) σ

  private variable
    i j : EffectId
    r s t : Row

  hit : ∀ i p → Occ p (atom i p i)
  hit i p with i ≟ i
  ... | yes _ = one
  ... | no diff with diff refl
  ...   | ()

  only : Occ p (atom i q j) → (j ≡ i) × (p ≡ q)
  only {i = i} {j = j} h with j ≟ i
  ... | yes e with h
  ...   | one = e , refl
  only {i = i} {j = j} h | no _ with h
  ...   | ()

  Compatible : Context → Row → Row → Set
  Compatible Γ r s = ∀ i {p q} → Occ p (r i) → Occ q (s i) → Γ ⊢ p ≡ⱼ q ⇒ Params i

  record Good (Γ : Context) (r : Row) (u : Universe) : Set where
    constructor good
    field
      context : ⊢ Γ
      entry : ∀ i {p} → Occ p (r i) → (Declaration.level (S i) ⊆ u) × (Γ ⊢ p ⇒ Params i)
      unique : Compatible Γ r r

  open Good public

  empty : ⊢ Γ → Good Γ ∅ u
  empty wf = good wf (λ i ()) (λ i ())

  singleton : Declaration.level (S i) ⊆ u → Γ ⊢ p ⇒ Params i → Good Γ (atom i p) u
  context (singleton le t) = sbWfCtx t
  entry (singleton {i = i} {p = p} le t) j h with only {i = i} {q = p} {j = j} h
  ... | refl , refl = le , t
  unique (singleton {i = i} {p = p} le t) j h k
    with only {i = i} {q = p} {j = j} h | only {i = i} {q = p} {j = j} k
  ... | refl , refl | _ , refl = sbEqRefl t

  join : Good Γ r u → Good Γ s u → Compatible Γ r s → Good Γ (r ⊔ s) u
  context (join a b c) = context a
  entry (join a b c) i (lhs h) = entry a i h
  entry (join a b c) i (rhs h) = entry b i h
  unique (join a b c) i (lhs h) (lhs k) = unique a i h k
  unique (join a b c) i (rhs h) (rhs k) = unique b i h k
  unique (join a b c) i (lhs h) (rhs k) = c i h k
  unique (join a b c) i (rhs h) (lhs k) = SbEqSym (c i k h)

  -- Sub-row witnesses are positive in parameter conversion. Two rows
  -- are equivalent when they cover one another.
  Covers : Context → Row → Row → Set
  Covers Γ r s = ∀ i {p} → Occ p (r i) →
    Σ[ q ∈ Substitution ] Occ q (s i) × (Γ ⊢ p ≡ⱼ q ⇒ Params i)

  Equivalent : Context → Row → Row → Set
  Equivalent Γ r s = Covers Γ r s × Covers Γ s r

  identity : Good Γ r u → Covers Γ r r
  identity a i h = _ , h , unique a i h h

  transitive : Covers Γ r s → Covers Γ s t → Covers Γ r t
  transitive f g i h = let q , k , eq = f i h
                           z , l , eq′ = g i k
    in z , l , SbEqTrans eq eq′

  compatible : Good Γ s u → Covers Γ r s → Compatible Γ r s
  compatible b f i h k = let q , l , eq = f i h in SbEqTrans eq (unique b i l k)

  -- Convertibility survives a change of context. This direction never
  -- needs a negative premise about two different parameter records.
  compatSub : Compatible Γ r s → Δ ⊢ σ ≡ⱼ τ ⇒ Γ → Compatible Δ (r [ σ ]ʳ) (s [ τ ]ʳ)
  compatSub {r = r} {s} c e i h k with pull {a = r i} h | pull {a = s i} k
  ... | _ , l , refl | _ , m , refl = SbEqComp (c i l m) e

  rowSub : Good Γ r u → Δ ⊢ σ ⇒ Γ → Good Δ (r [ σ ]ʳ) u
  context (rowSub r d) = sbWfCtx d
  entry (rowSub {r = r} a d) i h with pull {a = r i} h
  ... | _ , k , refl = let le , p = entry a i k in le , SbComp p d
  unique (rowSub a d) = compatSub (unique a) (sbEqRefl d)

  coverSub : Covers Γ r s → Δ ⊢ σ ≡ⱼ τ ⇒ Γ → Covers Δ (r [ σ ]ʳ) (s [ τ ]ʳ)
  coverSub {r = r} f e i h with pull {a = r i} h
  ... | _ , k , refl = let q , l , eq = f i k in _ , push l , SbEqComp eq e

  -- Characterize a checked join by its universal property on good rows.
  -- A conflicting pair has no common well-formed upper bound.
  intoLeft : Good Γ r u → Covers Γ r (r ⊔ s)
  intoLeft a i h = _ , lhs h , unique a i h h

  intoRight : Good Γ s u → Covers Γ s (r ⊔ s)
  intoRight b i h = _ , rhs h , unique b i h h

  least : Covers Γ r t → Covers Γ s t → Covers Γ (r ⊔ s) t
  least f g i (lhs h) = f i h
  least f g i (rhs h) = g i h

  common : Good Γ t u → Covers Γ r t → Covers Γ s t → Compatible Γ r s
  common c f g i h k = let z , l , eq = g i k
    in SbEqTrans (compatible c f i h l) (SbEqSym eq)

  idempotent : Good Γ r u → Equivalent Γ (r ⊔ r) r
  idempotent a = least (identity a) (identity a) , intoLeft a

  commute : Good Γ r u → Good Γ s u → Equivalent Γ (r ⊔ s) (s ⊔ r)
  commute a b = least (intoRight a) (intoLeft b) , least (intoRight b) (intoLeft a)

  subId : Good Γ r u → Equivalent Γ (r [ idₛ ]ʳ) r
  subId {r = r} a = to , from
    where
      to : Covers _ (r [ idₛ ]ʳ) r
      to i h with pull {a = r i} h
      ... | _ , k , refl = _ , k , SbEqIdᵣ (proj₂ (entry a i k)) (SbId (context a))

      from : Covers _ r (r [ idₛ ]ʳ)
      from i k = _ , push k , SbEqSym (SbEqIdᵣ (proj₂ (entry a i k)) (SbId (context a)))
