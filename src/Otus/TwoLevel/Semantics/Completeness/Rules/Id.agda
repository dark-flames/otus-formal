{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Rules.Id where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Completeness.Validity
open import Otus.TwoLevel.Semantics.Completeness.Rules.Subst

open Product
open Related

private
  variable
    Γ Δ : Context
    A B a a′ b b′ : Obj
    γ : Substitution
    u : Universe

validId : Γ ⊨ A ≡ B ∷ Univ u → Γ ⊨ a ≡ a′ ∷ A → Γ ⊨ b ≡ b′ ∷ A →
  Γ ⊨ Id A a b ≡ Id B a′ b′ ∷ Univ u
validId {u = u} (_ , AB) (_ , aa′) (_ , bb′) = lsuc u , λ env → let
    carrier = asTypes (AB env)
    atType Ta x = aa′ env
    atType Tb y = bb′ env
    code = idCode (result carrier) (retypeₗ Ta carrier (result x)) (retypeₗ Tb carrier (result y))
  in asTerms (related (ETmId (runₗ carrier) (runₗ x) (runₗ y))
                      (ETmId (runᵣ carrier) (runᵣ x) (runᵣ y)) code)

validRefl : Γ ⊨ a ≡ a ∷ A → Γ ⊨ Refl ≡ Refl ∷ Id A a a
validRefl (u , aa) = u , λ env → let
    atType T x = aa env
    R = ⟦El⟧ (result T)
    code = idCode (result T) (result x) (result x)
    ty = related (ETmId (runₗ T) (runₗ x) (runₗ x)) (ETmId (runᵣ T) (runᵣ x) (runᵣ x)) code
  in atType ty (related ETmRefl ETmRefl (PERRefl (~-left R (result x)) (~-right R (result x))))

idSubst : Δ ⊨ A ≡ A ∷ Univ u → Δ ⊨ a ≡ a ∷ A → Δ ⊨ b ≡ b ∷ A → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ Id A a b [ γ ]ₑ ≡ Id (A [ γ ]ₑ) (a [ γ ]ₑ) (b [ γ ]ₑ) ∷ Univ u
idSubst {u = u} A a b γ = lsuc u , λ env → let
    s = γ env
    ty = underSb (runₗ s) (runᵣ s) (asTypes (proj₂ (validId A a b) (result s)))
    push : ∀ {A a b γ ρ v} → ⟦ Id A a b [ γ ]ₑ ⟧ ρ ⇝ v →
      ⟦ Id (A [ γ ]ₑ) (a [ γ ]ₑ) (b [ γ ]ₑ) ⟧ ρ ⇝ v
    push = λ { (ETmSubst s (ETmId T x y)) → ETmId (ETmSubst s T) (ETmSubst s x) (ETmSubst s y) }
  in asTerms (related (runₗ ty) (push (runᵣ ty)) (result ty))
