{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Soundness where

open import Otus.Semantics.Soundness.Weakening public
open import Otus.Semantics.Soundness.Nat public
open import Otus.Semantics.Soundness.Relation public
open import Otus.Semantics.Soundness.Stability public
open import Otus.Semantics.Soundness.Coherence public
open import Otus.Semantics.Soundness.Reflection public
open import Otus.Semantics.Soundness.Environment public
open import Otus.Semantics.Soundness.Conversion public
import Otus.Semantics.Soundness.Rules.Subst
import Otus.Semantics.Soundness.Rules.Universe
import Otus.Semantics.Soundness.Rules.Pi
