{-# OPTIONS --without-K --safe #-}
module Otus.Effects.Dispatch where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Effects.Signature
open import Otus.Effects.Rows
open Product
open Optional
open Empty
open PropositionalEq using (_≡_; refl)
open Finite using (_≟_; yes; no)

module Dispatch {n} (S : Signature n) where
  open Rows S public

  private variable
    Γ Δ : Context
    p q σ : Substitution
    i j : EffectId
    r s t out : Row
    u v : Universe

  Absent : EffectId → Row → Set
  Absent i r = ∀ {p} → Occ p (r i) → ⊥

  disjoint : Absent i r → Compatible Γ (atom i p) r
  disjoint {i = i} {p = p} absent j h k with only {i = i} {q = p} {j = j} h
  ... | refl , _ with absent k
  ...   | ()

  -- Static information carried by one frame. In particular this does
  -- not require the output to omit i. A clause may raise i again with
  -- a different parameter record, outside the scope of this frame.
  record Frame (Γ : Context) (i : EffectId) (p : Substitution) (r out : Row) : Set where
    field
      inputOK : Compatible Γ r r
      target : Occ p (r i)
      other : ∀ j → (j ≡ i → ⊥) → ∀ {q} → Occ q (r j) →
        Σ[ z ∈ Substitution ] Occ z (out j) × (Γ ⊢ q ≡ⱼ z ⇒ Params j)

  open Frame

  -- Eliminate the explicitly disjoint remainder from the handler rule.
  handle : Declaration.level (S i) ⊆ u → Γ ⊢ p ⇒ Params i →
    Good Γ r u → Absent i r → Good Γ out v → Covers Γ r out →
    Frame Γ i p (atom i p ⊔ r) out
  inputOK (handle {i = i} {p = p} le g a d b f) =
    unique (join (singleton {i = i} le g) a (disjoint {i = i} {p = p} d))
  target (handle {i = i} {p = p} le g a d b f) = lhs (hit i p)
  other (handle {i = i} {p = p} le g a d b f) j ne (lhs h)
    with ne (proj₁ (only {i = i} {q = p} {j = j} h))
  ... | ()
  other (handle le g a d b f) j ne (rhs k) = f j k

  -- Row projection of the active evaluation context, innermost first.
  -- Neither handling nor forwarding introduces a variable into Γ.
  data Stack (Γ : Context) : Row → Row → Set where
    done : Stack Γ r r
    sequence : Compatible Γ r s → Stack Γ (r ⊔ s) out → Stack Γ r out
    widen : Covers Γ r s → Stack Γ s out → Stack Γ r out
    install : Frame Γ i p r s → Stack Γ s out → Stack Γ r out

  -- A lookup compares only global names. The returned parameters are
  -- those of the first matching frame, with no conversion test.
  lookup : EffectId → Stack Γ r out → Maybe Substitution
  lookup i done = nothing
  lookup i (sequence _ k) = lookup i k
  lookup i (widen _ k) = lookup i k
  lookup i (install {i = j} {p = p} _ k) with i ≟ j
  ... | yes _ = just p
  ... | no _ = lookup i k

  Tracks : Context → EffectId → Substitution → Row → Set
  Tracks Γ i p r = Σ[ q ∈ Substitution ] Occ q (r i) × (Γ ⊢ p ≡ⱼ q ⇒ Params i)

  Outcome : Context → EffectId → Substitution → Row → Maybe Substitution → Set
  Outcome Γ i p out nothing = Tracks Γ i p out
  Outcome Γ i p out (just q) = Γ ⊢ p ≡ⱼ q ⇒ Params i

  nearest : (k : Stack Γ r out) → Tracks Γ i p r → Outcome Γ i p out (lookup i k)
  nearest done t = t
  nearest (sequence _ k) (q , h , eq) = nearest k (q , lhs h , eq)
  nearest {i = i} (widen cover k) (q , h , eq) = let z , l , e = cover i h
    in nearest k (z , l , SbEqTrans eq e)
  nearest {i = i} (install {i = j} f k) (q , h , eq) with i ≟ j
  ... | yes refl = SbEqTrans eq (inputOK f i h (target f))
  ... | no ne = let z , l , e = other f i ne h in nearest k (z , l , SbEqTrans eq e)

  -- Start with a singleton perform. No active request can survive at
  -- an empty output row, as required at a pure splice.
  perform : Γ ⊢ p ⇒ Params i → (k : Stack Γ (atom i p) out) → Outcome Γ i p out (lookup i k)
  perform {p = p} {i = i} g k = nearest k (p , hit i p , sbEqRefl g)

  pure : Γ ⊢ p ⇒ Params i → (k : Stack Γ (atom i p) ∅) → lookup i k ≡ nothing → ⊥
  pure {i = i} g k e with lookup i k | perform {i = i} g k
  ... | just _ | _ with e
  ...   | ()
  pure {i = i} g k e | nothing | _ , () , _

  -- Transport the arguments and the dependent response type across the
  -- actual match, not just across a supplied equality of parameters.
  selected : (l : Op i) → ∀ {xs} → Γ ⊢ p ⇒ Params i → At.Args i l Γ p xs →
    (k : Stack Γ (atom i p) out) → lookup i k ≡ just q →
    At.Args i l Γ q xs × (Γ ⊢ At.Result i l p xs ≡ⱼ At.Result i l q xs)
  selected {i = i} l g a k e with lookup i k | perform {i = i} g k
  ... | nothing | _ with e
  ...   | ()
  selected {i = i} l g a k refl | just _ | eq = At.convert i l eq a

  frameSub : Frame Γ i p r out → Δ ⊢ σ ⇒ Γ → Frame Δ i (p ∘ σ) (r [ σ ]ʳ) (out [ σ ]ʳ)
  inputOK (frameSub f d) = compatSub (inputOK f) (sbEqRefl d)
  target (frameSub f d) = push (target f)
  other (frameSub {r = r} f d) j ne h with pull {a = r j} h
  ... | _ , l , refl = let z , k , eq = other f j ne l in _ , push k , SbEqComp eq (sbEqRefl d)

  stackSub : Stack Γ r out → Δ ⊢ σ ⇒ Γ → Stack Δ (r [ σ ]ʳ) (out [ σ ]ʳ)
  stackSub done d = done
  stackSub (sequence c k) d = sequence (compatSub c (sbEqRefl d)) (stackSub k d)
  stackSub (widen f k) d = widen (coverSub f (sbEqRefl d)) (stackSub k d)
  stackSub (install f k) d = install (frameSub f d) (stackSub k d)

  applySub : Maybe Substitution → Substitution → Maybe Substitution
  applySub nothing σ = nothing
  applySub (just p) σ = just (p ∘ σ)

  lookupSub : (i : EffectId) (k : Stack Γ r out) (d : Δ ⊢ σ ⇒ Γ) →
    lookup i (stackSub k d) ≡ applySub (lookup i k) σ
  lookupSub i done d = refl
  lookupSub i (sequence _ k) d = lookupSub i k d
  lookupSub i (widen _ k) d = lookupSub i k d
  lookupSub i (install {i = j} f k) d with i ≟ j
  ... | yes _ = refl
  ... | no _ = lookupSub i k d
