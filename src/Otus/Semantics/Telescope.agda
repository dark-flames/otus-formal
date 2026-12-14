{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Telescope where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Semantics.Normal
open import Otus.Semantics.Normalization

open Optional using (just; nothing)

open PropositionalEq using (refl)
open Product
open Empty

private
  variable
    ι : Stage
    Γ : Context
    Θ : Tele ι
    r A T a : Entry ι
    ρ : Env
    v w t V : Bound ι
    j k n x : ℕ

  -- Readback of Sig Θ witnesses the exact number of fields available
  -- in a value. In particular a neutral at Sig₀ cannot be split.
  data Size {ι : Stage} : Bound ι → ℕ → Set where
    empty : Size VTuple₀ 0
    neutral : ∀ {e} → Size (↑ e ∷ VSig₀) 0
    one : Split v t nothing → Size v 1
    more : Split v t (just w) → Size w (suc n) → Size v (suc (suc n))

  size : (Θ : Tele ι) → ⟦ Sig Θ ⟧ ρ ⇝ V → ⌈ ↓ v ∷ V ⌉ x ≡ᵣ a → Size v (len Θ)
  size εₜ ETmSig₀ RbTuple₀ = empty
  size εₜ ETmSig₀ (RbN₀ _) = neutral
  size (_ ▷ εₜ) (ETmSig₁ _) (RbTuple₁ s _) = one s
  size (_ ▷ Θ@(_ ▷ _)) (ETmSigma _ _) (RbPair s (EClosure₁ ty) _ rb) = more s (size Θ ty rb)

  headBound : ∀ {rest} → Split v t rest → Size v n → 1 ≤ n
  headBound () empty
  headBound () neutral
  headBound _ (one _) = s≤s z≤n
  headBound _ (more _ _) = s≤s z≤n

  -- A successful Snd consumes one field and leaves at least one.
  stepBound : Split v t (just w) → (∀ {m} → Size w (suc m) → j ≤ suc m) → Size v n → suc j ≤ n
  stepBound () _ empty
  stepBound () _ neutral
  stepBound s _ (one q) with () ← proj₂ (splitCong refl s q)
  stepBound s rest (more q fields) with proj₂ (pairSplitCong refl s q)
  ... | refl = s≤s (rest fields)

  -- Work backwards along the actual chain of second projections.
  dropBound : ∀ k → ⟦ r ⟧ ρ ⇝ v → Size v n → ⟦ dropFields r k ⟧ ρ ⇝ w →
    (∀ {m} → Size w m → j ≤ m) → k + j ≤ n
  dropBound zero run fields d bound with evalCong refl refl run d
  ... | refl = bound fields
  dropBound {j = j} (suc k) run fields (ETmSnd d s) bound rewrite PropositionalEq.≡-sym (+-suc k j) =
    dropBound k run fields d (stepBound s bound)

-- At the reflected environment, even evaluation of the raw operations
-- enforces the length bounds, regardless of the proposed result type.
projEvalBound : Γ ⊢ r ∷ Sig Θ → ↑ Γ ⇝ ρ → ⟦ Proj r k ⟧ ρ ⇝ v → k + 1 ≤ len Θ
projEvalBound {Θ = Θ} {k = k} p ctx′ (ETmFst d s) with normalization p
... | _ , nbe ctx _ ty run rb , _ with evalCtxCong refl ctx ctx′
... | refl = dropBound k run (size Θ ty rb) d (headBound s)

tailEvalBound : Γ ⊢ r ∷ Sig Θ → ↑ Γ ⇝ ρ → ⟦ Tail r k ⟧ ρ ⇝ v → k + 3 ≤ len Θ
tailEvalBound {Θ = Θ} {k = k} p ctx′ (ETmPair _ (ETmSnd d s)) with normalization p
... | _ , nbe ctx _ ty run rb , _ with evalCtxCong refl ctx ctx′
... | refl rewrite +-suc k 2 = dropBound (suc k) run (size Θ ty rb) d (stepBound s (λ _ → s≤s z≤n))

-- Converses of projAt and tailAt for arbitrary typing derivations.
projBound : Γ ⊢ r ∷ Sig Θ → Γ ⊢ Proj r k ∷ T → k + 1 ≤ len Θ
projBound {k = k} p q with normalization q
... | _ , nbe ctx _ _ run _ , _ = projEvalBound {k = k} p ctx run

tailBound : Γ ⊢ r ∷ Sig Θ → Γ ⊢ Tail r k ∷ T → k + 3 ≤ len Θ
tailBound {k = k} p q with normalization q
... | _ , nbe ctx _ _ run _ , _ = tailEvalBound {k = k} p ctx run

-- These exclusions do not need a typing premise on the source.
noEmptyTail : Γ ⊢ Tail r k ∷ Sig₀ → ⊥
noEmptyTail p with normalization p
... | _ , nbe _ _ ETmSig₀ (ETmPair _ _) () , _

noSingletonTail : Γ ⊢ Tail r k ∷ Sig₁ A → ⊥
noSingletonTail p with normalization p
... | _ , nbe _ _ (ETmSig₁ _) (ETmPair _ _) (RbTuple₁ () _) , _
