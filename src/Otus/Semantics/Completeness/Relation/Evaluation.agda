{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Relation.Evaluation where

open import Otus.Utils
open import Otus.Semantics.Completeness.Relation.PER using (_~_∈ᵣ_)

open Relation
open Level using (0ℓ)

-- Two partial operations terminate with related results.
record Related {D : Set} (L R : D → Set) (S : Rel D 0ℓ) : Set where
  constructor related
  field
    {left right} : D
    runₗ : L left
    runᵣ : R right
    result : left ~ right ∈ᵣ S
