{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Rules.Bridge where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation
open import Otus.TwoLevel.Semantics.Completeness.Validity
open import Otus.Semantics.Completeness.Relation.Evaluation

open Product
open Related
open Layer using (PERUnivLift)

private
  variable
    Γ : Context
    A B a b : Val
    X Y t t′ k k′ : Obj
    u v : Universe
    j : ℕ
    ρ θ : Env

validLift : Γ ⊨ X ≡ Y ∷ Uo u → Γ ⊨ LiftT X ≡ LiftT Y ∷ Uv u
validLift {u = u} (_ , p) = lsuc u , λ e → let related l r h = asTypes (p e)
  in asTerms (related (ETmLift l) (ETmLift r) (PERUnivLift h))

validQuote : Γ ⊨ t ≡ t′ ∷ X → Γ ⊨ Quote t ≡ Quote t′ ∷ LiftT X
validQuote (u , p) = u , λ e → let atType (related l r h) (related a b q) = p e
  in atType (related (ETmLift l) (ETmLift r) (PERUnivLift h)) (related (ETmQuote a) (ETmQuote b) (PERQuote q))

validSplice : Γ ⊨ a ≡ b ∷ LiftT X → Γ ⊨ Splice a ≡ Splice b ∷ X
validSplice (u , p) = u , λ e → run (p e)
  where
    run : ρ ∣ θ ⊨[ u ] a ≡ b ∷ LiftT X → ρ ∣ θ ⊨[ u ] Splice a ≡ Splice b ∷ X
    run (atType (related (ETmLift l) (ETmLift r) (PERUnivLift h)) (related a b (PERQuote q))) =
      atType (related l r h) (related (ETmSplice a ESplice) (ETmSplice b ESplice) q)
    run (atType (related (ETmLift l) (ETmLift r) (PERUnivLift h)) (related a b (PERLiftNe _ q))) =
      atType (related l r h) (related (ETmSplice a ESpliceN) (ETmSplice b ESpliceN) q)
