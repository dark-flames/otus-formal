{-# OPTIONS --without-K --safe #-}

module Otus.TwoLevel.Syntax.Typed.Presupposition.Base where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped

open Nat

private
  variable
    π : Arrow _ _
    u u₁ u₂ : Universe
    x y n : ℕ
    ι : Stage
    s : Sort
    X Y t t′ k k′ : Comp
    Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ Θ Ξ : Context
    γ γ₁ γ₂ γ₃ δ δ₁ δ₂ ξ : Substitution
    A A₁ A₂ B C D : Tm _
    P Q d d′ : Obj
    r r′ : Obj
    p q f g a a₁ a₂ b b₁ b₂ c c₁ c₂ : Tm _

infix 6 ⊢_ _⊢_∈ᵤ_ _⊢_≡ⱼ_∈ᵤ_ _⊢_ _⊢_∷_ _⊢_⇒_ ⊢_≡ⱼ_ _⊢_≡ⱼ_ _⊢_≡ⱼ_⇒_ _⊢_≡ⱼ_∷_

data ⊢_ : Context → Set
data _⊢_∷_ : ∀ {s} → Context → Tm s → Tm s → Set
data _⊢_⇒_ : Context → Substitution → Context → Set
data ⊢_≡ⱼ_ : Context → Context → Set
data _⊢_≡ⱼ_⇒_ : Context → Substitution → Substitution → Context → Set
data _⊢_≡ⱼ_∷_ : ∀ {s} → Context → Tm s → Tm s → Tm s → Set

_⊢_∈ᵤ_ : ∀ {s} → Context → Tm s → Universe → Set
_⊢_∈ᵤ_ Γ A u = Γ ⊢ A ∷ Univ u

_⊢_≡ⱼ_∈ᵤ_ : ∀ {s} → Context → Tm s → Tm s → Universe → Set
_⊢_≡ⱼ_∈ᵤ_ Γ A B u = Γ ⊢ A ≡ⱼ B ∷ Univ u

record _⊢_ {s : Sort} (Γ : Context) (A : Tm s) : Set where
  inductive
  constructor tyJdg
  field
    tyUniv : Universe
    Γ⊢A∷U  : Γ ⊢ A ∈ᵤ tyUniv

record _⊢_≡ⱼ_ {s : Sort} (Γ : Context) (A B : Tm s) : Set where
  inductive
  constructor tyEqJdg
  field
    tyUniv  : Universe
    Γ⊢A≡B∷U : Γ ⊢ A ≡ⱼ B ∈ᵤ tyUniv

data ⊢_ where
  CEmp : ⊢ ε
  CExt : ⊢ Γ → Γ ⊢ A
      -----------------
       → ⊢ Γ ◁ A
open ⊢_

data _⊢_∷_ where
  TmVarᶻ : Γ ⊢ A
    → Γ ◁ A ⊢ Var 0 ∷ A [ drop 1 ]ₑ
  TmVarˢ : Γ ⊢ Var x ∷ A → Γ ⊢ B
    → Γ ◁ B ⊢ Var (suc x) ∷ A [ drop 1 ]ₑ
  TmPi : Γ ⊢ A ∷ Univ u₁ → Γ ◁ A ⊢ B ∷ Univ u₂
    → Γ ⊢ Pi π A B ∷ Univ (u₁ ⊔ᵤ u₂)
  TmLam : Γ ⊢ A → Γ ◁ A ⊢ b ∷ B
    → Γ ⊢ Lam π b ∷ Pi π A B
  TmApp : Γ ⊢ f ∷ Pi π A B → Γ ⊢ a ∷ A
    → Γ ⊢ f ∙[ π ] a ∷ B [ idₛ ◀ a ]ₑ
  TmSig₀ : ⊢ Γ
    → Γ ⊢ Sig₀ {ι} ∈ᵤ univ₀
  TmTuple₀ : ⊢ Γ
    → Γ ⊢ Tuple₀ {ι} ∷ Sig₀
  TmSig₁ : Γ ⊢ A ∈ᵤ u
    → Γ ⊢ Sig₁ A ∈ᵤ u
  TmTuple₁ : Γ ⊢ a ∷ A
    → Γ ⊢ Tuple₁ a ∷ Sig₁ A
  TmFst₁ : Γ ⊢ A → Γ ⊢ p ∷ Sig₁ A
    → Γ ⊢ Fst p ∷ A
  TmSnd₁ : Γ ⊢ A → Γ ⊢ p ∷ Sig₁ A
    → Γ ⊢ Snd p ∷ Sig₀
  TmSigma : Γ ⊢ A ∈ᵤ u₁ → Γ ◁ A ⊢ B ∈ᵤ u₂
    → Γ ⊢ Sigma A B ∈ᵤ (u₁ ⊔ᵤ u₂)
  TmPair : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ a ∷ A → Γ ⊢ b ∷ B [ idₛ ◀ a ]ₑ
    → Γ ⊢ Pair a b ∷ Sigma A B
  TmFst : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ p ∷ Sigma A B
    → Γ ⊢ Fst p ∷ A
  TmSnd : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ p ∷ Sigma A B
    → Γ ⊢ Snd p ∷ B [ idₛ ◀ Fst p ]ₑ
  TmId : Γ ⊢ A ∈ᵤ u → Γ ⊢ a ∷ A → Γ ⊢ b ∷ A
    → Γ ⊢ Id A a b ∈ᵤ u
  TmRefl : Γ ⊢ a ∷ A
    → Γ ⊢ Refl ∷ Id A a a
  TmJ : Γ ⊢ A ∈ᵤ u₁ → Γ ⊢ a ∷ A → Γ ⊢ b ∷ A
    → Γ ⊢ P ∷ Motive A a u₂ → Γ ⊢ d ∷ P ∙[ object ] a ∙[ object ] Refl → Γ ⊢ p ∷ Id A a b
    -- -----------------------------------------------------------
    → Γ ⊢ J A a b P d p ∷ P ∙[ object ] b ∙[ object ] p
  TmNat : ⊢ Γ
    → Γ ⊢ Nat ∷ Univ univ₀
  TmZero : ⊢ Γ
    → Γ ⊢ Zero ∷ Nat
  TmSucc : Γ ⊢ a ∷ Nat
    → Γ ⊢ Succ a ∷ Nat
  TmNatElim : Γ ◁ Nat ⊢ A → Γ ⊢ a ∷ A [ idₛ ◀ Zero ]ₑ
    → Γ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ
    → Γ ⊢ c ∷ Nat
    -- -----------------
    → Γ ⊢ NatElim A a b c ∷ A [ idₛ ◀ c ]ₑ
  TmLiftT : Γ ⊢ A ∈ᵤ u → Γ ⊢ LiftT A ∈ᵤ u
  TmQuote : Γ ⊢ r ∷ A → Γ ⊢ Quote r ∷ LiftT A
  TmSplice : Γ ⊢ A → Γ ⊢ a ∷ LiftT A → Γ ⊢ Splice a ∷ A
  TmU : Γ ⊢ X ∈ᵤ u → Γ ⊢ U X ∈ᵤ u
  TmThunk : Γ ⊢ t ∷ X → Γ ⊢ Thunk t ∷ U X
  TmForce : Γ ⊢ X → Γ ⊢ a ∷ U X → Γ ⊢ Force a ∷ X
  TmFree : Γ ⊢ A ∈ᵤ u → Γ ⊢ Free n A ∈ᵤ u
  TmRet : Γ ⊢ a ∷ A → Γ ⊢ Ret n a ∷ Free n A
  TmBind : Γ ⊢ A → Γ ⊢ X → Γ ⊢ t ∷ Free n A → Γ ⊢ k ∷ Cont A X
    → Γ ⊢ Bind n A X t k ∷ X
  TmSubst : Δ ⊢ a ∷ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ a [ γ ]ₑ ∷ A [ γ ]ₑ
  TmUniv : ⊢ Γ
    → Γ ⊢ Univ {s} u ∷ Univ (lsuc u)
  TmCum : Γ ⊢ A ∷ Univ u
    → Γ ⊢ A ∷ Univ (lsuc u)
  TmTyConv : Γ ⊢ a ∷ A → Γ ⊢ A ≡ⱼ B
    → Γ ⊢ a ∷ B
open _⊢_∷_

data _⊢_⇒_ where
  SbId : ⊢ Γ → Γ ⊢ idₛ ⇒ Γ
  SbDropˢ : Γ ⊢ drop x ⇒ Δ → Γ ⊢ A
    → Γ ◁ A ⊢ drop (1 + x) ⇒ Δ
  SbExt : Γ ⊢ γ ⇒ Δ → Δ ⊢ A → Γ ⊢ a ∷ (A [ γ ]ₑ)
    → Γ ⊢ γ ◀ a ⇒ Δ ◁ A
  SbComp : Δ ⊢ δ ⇒ Ξ → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ δ ∘ γ ⇒ Ξ
  SbConv : Γ ⊢ γ ⇒ Δ₁ → ⊢ Δ₁ ≡ⱼ Δ₂
    → Γ ⊢ γ ⇒ Δ₂
open _⊢_⇒_

data ⊢_≡ⱼ_ where
  CEqEmp : ⊢ ε ≡ⱼ ε
  CEqExt :  ⊢ Γ ≡ⱼ Δ
    → Γ ⊢ A → Γ ⊢ B → Γ ⊢ A ≡ⱼ B
    → Δ ⊢ A → Δ ⊢ B → Δ ⊢ A ≡ⱼ B
    → ⊢ Γ ◁ A ≡ⱼ Δ ◁ B
open ⊢_≡ⱼ_

data _⊢_≡ⱼ_∷_ where
---- Eq
  TmEqSym : Γ ⊢ a ≡ⱼ b ∷ A
    → Γ ⊢ b ≡ⱼ a ∷ A
  TmEqTrans : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ b ≡ⱼ c ∷ A
    → Γ ⊢ a ≡ⱼ c ∷ A
---- Congruence
  TmEqLam : Γ ⊢ A → Γ ◁ A ⊢ a ≡ⱼ b ∷ B -- The left domain supports context conversion.
    → Γ ⊢ Lam π a ≡ⱼ Lam π b ∷ Pi π A B
  TmEqPi : Γ ⊢ A → Γ ⊢ A ≡ⱼ B ∷ Univ u₁ → Γ ◁ A ⊢ C ≡ⱼ D ∷ Univ u₂ -- The left domain supports context conversion.
    → Γ ⊢ Pi π A C ≡ⱼ Pi π B D ∷ Univ (u₁ ⊔ᵤ u₂)
  TmEqApp : Γ ⊢ Pi π A B → Γ ⊢ f ≡ⱼ g ∷ Pi π A B → Γ ⊢ a ≡ⱼ b ∷ A
    → Γ ⊢ f ∙[ π ] a ≡ⱼ g ∙[ π ] b ∷ B [ idₛ ◀ a ]ₑ
  TmEqSig₁ : Γ ⊢ A ≡ⱼ B ∈ᵤ u
    → Γ ⊢ Sig₁ A ≡ⱼ Sig₁ B ∈ᵤ u
  TmEqTuple₁ : Γ ⊢ a ≡ⱼ b ∷ A
    → Γ ⊢ Tuple₁ a ≡ⱼ Tuple₁ b ∷ Sig₁ A
  TmEqFst₁ : Γ ⊢ A → Γ ⊢ p ≡ⱼ q ∷ Sig₁ A
    → Γ ⊢ Fst p ≡ⱼ Fst q ∷ A
  TmEqSnd₁ : Γ ⊢ A → Γ ⊢ p ≡ⱼ q ∷ Sig₁ A
    → Γ ⊢ Snd p ≡ⱼ Snd q ∷ Sig₀
  TmEqSigma : Γ ⊢ A → Γ ⊢ A ≡ⱼ B ∈ᵤ u₁ → Γ ◁ A ⊢ C ≡ⱼ D ∈ᵤ u₂
    → Γ ⊢ Sigma A C ≡ⱼ Sigma B D ∈ᵤ (u₁ ⊔ᵤ u₂)
  TmEqPair : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ a₁ ≡ⱼ a₂ ∷ A → Γ ⊢ b₁ ≡ⱼ b₂ ∷ B [ idₛ ◀ a₁ ]ₑ
    → Γ ⊢ Pair a₁ b₁ ≡ⱼ Pair a₂ b₂ ∷ Sigma A B
  TmEqFst : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ p ≡ⱼ q ∷ Sigma A B
    → Γ ⊢ Fst p ≡ⱼ Fst q ∷ A
  TmEqSnd : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ p ≡ⱼ q ∷ Sigma A B
    → Γ ⊢ Snd p ≡ⱼ Snd q ∷ B [ idₛ ◀ Fst p ]ₑ
  TmEqId : Γ ⊢ A ≡ⱼ B ∈ᵤ u → Γ ⊢ a₁ ≡ⱼ a₂ ∷ A → Γ ⊢ b₁ ≡ⱼ b₂ ∷ A
    → Γ ⊢ Id A a₁ b₁ ≡ⱼ Id B a₂ b₂ ∈ᵤ u
  TmEqJ : Γ ⊢ A ≡ⱼ B ∈ᵤ u₁ → Γ ⊢ a₁ ≡ⱼ a₂ ∷ A → Γ ⊢ b₁ ≡ⱼ b₂ ∷ A
    → Γ ⊢ P ≡ⱼ Q ∷ Motive A a₁ u₂ → Γ ⊢ d ≡ⱼ d′ ∷ P ∙[ object ] a₁ ∙[ object ] Refl → Γ ⊢ p ≡ⱼ q ∷ Id A a₁ b₁
    -- -----------------------------------------------------------------------------
    → Γ ⊢ J A a₁ b₁ P d p ≡ⱼ J B a₂ b₂ Q d′ q ∷ P ∙[ object ] b₁ ∙[ object ] p
  TmEqSucc : Γ ⊢ a ≡ⱼ b ∷ Nat
    → Γ ⊢ Succ a ≡ⱼ Succ b ∷ Nat
  TmEqNatElim : Γ ◁ Nat ⊢ A₁
    → Γ ◁ Nat ⊢ A₁ ≡ⱼ A₂
    → Γ ⊢ a₁ ≡ⱼ a₂ ∷ A₁ [ idₛ ◀ Zero ]ₑ
    → Γ ◁ Nat ◁ A₁ ⊢ b₁ ≡ⱼ b₂ ∷ A₁ [ drop 2 ◀ Succ (Var 1) ]ₑ
    → Γ ⊢ c₁ ≡ⱼ c₂ ∷ Nat
    -- -----------------
    → Γ ⊢ NatElim A₁ a₁ b₁ c₁ ≡ⱼ NatElim A₂ a₂ b₂ c₂ ∷ A₁ [ idₛ ◀ c₁ ]ₑ
  TmEqLiftT : Γ ⊢ A ≡ⱼ B ∈ᵤ u → Γ ⊢ LiftT A ≡ⱼ LiftT B ∈ᵤ u
  TmEqQuote : Γ ⊢ r ≡ⱼ r′ ∷ A → Γ ⊢ Quote r ≡ⱼ Quote r′ ∷ LiftT A
  TmEqSplice : Γ ⊢ A → Γ ⊢ a ≡ⱼ b ∷ LiftT A → Γ ⊢ Splice a ≡ⱼ Splice b ∷ A
  TmEqU : Γ ⊢ X ≡ⱼ Y ∈ᵤ u → Γ ⊢ U X ≡ⱼ U Y ∈ᵤ u
  TmEqThunk : Γ ⊢ t ≡ⱼ t′ ∷ X → Γ ⊢ Thunk t ≡ⱼ Thunk t′ ∷ U X
  TmEqForce : Γ ⊢ X → Γ ⊢ a ≡ⱼ b ∷ U X → Γ ⊢ Force a ≡ⱼ Force b ∷ X
  TmEqFree : Γ ⊢ A ≡ⱼ B ∈ᵤ u → Γ ⊢ Free n A ≡ⱼ Free n B ∈ᵤ u
  TmEqRet : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ Ret n a ≡ⱼ Ret n b ∷ Free n A
  TmEqBind : Γ ⊢ A ≡ⱼ B → Γ ⊢ X ≡ⱼ Y → Γ ⊢ t ≡ⱼ t′ ∷ Free n A → Γ ⊢ k ≡ⱼ k′ ∷ Cont A X
    → Γ ⊢ Bind n A X t k ≡ⱼ Bind n B Y t′ k′ ∷ X
  TmEqSubst : Δ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
    → Γ ⊢ a [ γ₁ ]ₑ ≡ⱼ b [ γ₂ ]ₑ ∷ A [ γ₁ ]ₑ
  TmEqCum : Γ ⊢ A ≡ⱼ B ∷ Univ u
    → Γ ⊢ A ≡ⱼ B ∷ Univ (lsuc u)
  TmEqConv : Γ ⊢ a ≡ⱼ b ∷ A → Γ ⊢ A ≡ⱼ B
    → Γ ⊢ a ≡ⱼ b ∷ B
---- Subst Computation
  TmEqSubstId : Γ ⊢ a ∷ A
    → Γ ⊢ a [ idₛ ]ₑ ≡ⱼ a ∷ A
  TmEqSubstVarExt : Δ ⊢ Var 0 ∷ A → Γ ⊢ γ ◀ a ⇒ Δ
    → Γ ⊢ Var 0 [ γ ◀ a ]ₑ ≡ⱼ a ∷ A [ γ ◀ a ]ₑ
  TmEqSubstVarDrop : Δ ⊢ Var x ∷ A → Γ ⊢ drop y ⇒ Δ
    → Γ ⊢ Var x [ drop y ]ₑ ≡ⱼ Var (y + x) ∷ (A [ drop y ]ₑ)
  TmEqLamSubst : Δ ⊢ Lam π a ∷ Pi π A B → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Lam π a [ γ ]ₑ ≡ⱼ Lam π (a [ liftAt A γ ]ₑ) ∷ Pi π A B [ γ ]ₑ
  TmEqPiSubst : Δ ⊢ Pi π A B ∷ Univ u → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Pi π A B [ γ ]ₑ ≡ⱼ Pi π (A [ γ ]ₑ) (B [ liftAt A γ ]ₑ) ∷ Univ u
  TmEqAppSubst : Δ ⊢ f ∙[ π ] a ∷ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ f ∙[ π ] a [ γ ]ₑ ≡ⱼ (f [ γ ]ₑ) ∙[ π ] (a [ γ ]ₑ) ∷ (A [ γ ]ₑ)
  TmEqSig₀Subst : Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Sig₀ {ι} [ γ ]ₑ ≡ⱼ Sig₀ ∈ᵤ univ₀
  TmEqTuple₀Subst : Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Tuple₀ {ι} [ γ ]ₑ ≡ⱼ Tuple₀ ∷ Sig₀
  TmEqSig₁Subst : Δ ⊢ A ∈ᵤ u → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Sig₁ A [ γ ]ₑ ≡ⱼ Sig₁ (A [ γ ]ₑ) ∈ᵤ u
  TmEqTuple₁Subst : Δ ⊢ a ∷ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Tuple₁ a [ γ ]ₑ ≡ⱼ Tuple₁ (a [ γ ]ₑ) ∷ Sig₁ A [ γ ]ₑ
  TmEqSigmaSubst : Δ ⊢ A ∈ᵤ u₁ → Δ ◁ A ⊢ B ∈ᵤ u₂ → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Sigma A B [ γ ]ₑ ≡ⱼ Sigma (A [ γ ]ₑ) (B [ liftAt A γ ]ₑ) ∈ᵤ (u₁ ⊔ᵤ u₂)
  TmEqPairSubst : Δ ⊢ A → Δ ◁ A ⊢ B → Δ ⊢ a ∷ A → Δ ⊢ b ∷ B [ idₛ ◀ a ]ₑ → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Pair a b [ γ ]ₑ ≡ⱼ Pair (a [ γ ]ₑ) (b [ γ ]ₑ) ∷ Sigma A B [ γ ]ₑ
  TmEqFst₁Subst : Δ ⊢ A → Δ ⊢ p ∷ Sig₁ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Fst p [ γ ]ₑ ≡ⱼ Fst (p [ γ ]ₑ) ∷ (A [ γ ]ₑ)
  TmEqFstSubst : Δ ⊢ A → Δ ◁ A ⊢ B → Δ ⊢ p ∷ Sigma A B → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Fst p [ γ ]ₑ ≡ⱼ Fst (p [ γ ]ₑ) ∷ (A [ γ ]ₑ)
  TmEqSnd₁Subst : Δ ⊢ A → Δ ⊢ p ∷ Sig₁ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Snd p [ γ ]ₑ ≡ⱼ Snd (p [ γ ]ₑ) ∷ (Sig₀ [ γ ]ₑ)
  TmEqSndSubst : Δ ⊢ A → Δ ◁ A ⊢ B → Δ ⊢ p ∷ Sigma A B → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Snd p [ γ ]ₑ ≡ⱼ Snd (p [ γ ]ₑ) ∷ (B [ idₛ ◀ Fst p ]ₑ [ γ ]ₑ)
  TmEqIdSubst : Δ ⊢ A ∈ᵤ u → Δ ⊢ a ∷ A → Δ ⊢ b ∷ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Id A a b [ γ ]ₑ ≡ⱼ Id (A [ γ ]ₑ) (a [ γ ]ₑ) (b [ γ ]ₑ) ∈ᵤ u
  TmEqReflSubst : Δ ⊢ a ∷ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Refl [ γ ]ₑ ≡ⱼ Refl ∷ Id A a a [ γ ]ₑ
  TmEqJSubst : Δ ⊢ J A a b P d p ∷ C → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ J A a b P d p [ γ ]ₑ ≡ⱼ
          J (A [ γ ]ₑ) (a [ γ ]ₑ) (b [ γ ]ₑ) (P [ γ ]ₑ) (d [ γ ]ₑ) (p [ γ ]ₑ) ∷ C [ γ ]ₑ
  TmEqNatSubst : Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Nat [ γ ]ₑ ≡ⱼ Nat ∷ Univ univ₀
  TmEqZeroSubst : Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Zero [ γ ]ₑ ≡ⱼ Zero ∷ Nat
  TmEqSuccSubst : Δ ⊢ Succ a ∷ Nat → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Succ a [ γ ]ₑ ≡ⱼ Succ (a [ γ ]ₑ) ∷ Nat
  TmEqNatElimSubst : Δ ⊢ NatElim A a b c ∷ A [ idₛ ◀ c ]ₑ → Γ ⊢ γ ⇒ Δ
    -- -----------------
    → Γ ⊢ NatElim A a b c [ γ ]ₑ ≡ⱼ NatElim (A [ lift 𝕠 γ ]ₑ) (a [ γ ]ₑ) (b [ lift 𝕠 (lift 𝕠 γ) ]ₑ) (c [ γ ]ₑ) ∷ A [ idₛ ◀ c ]ₑ [ γ ]ₑ
  TmEqLiftTSubst : Δ ⊢ A ∈ᵤ u → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ LiftT A [ γ ]ₑ ≡ⱼ LiftT (A [ γ ]ₑ) ∈ᵤ u
  TmEqQuoteSubst : Δ ⊢ r ∷ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Quote r [ γ ]ₑ ≡ⱼ Quote (r [ γ ]ₑ) ∷ LiftT A [ γ ]ₑ
  TmEqSpliceSubst : Δ ⊢ A → Δ ⊢ a ∷ LiftT A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Splice a [ γ ]ₑ ≡ⱼ Splice (a [ γ ]ₑ) ∷ A [ γ ]ₑ
  TmEqThunkTySubst : Δ ⊢ X ∈ᵤ u → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ U X [ γ ]ₑ ≡ⱼ U (X [ γ ]ₑ) ∈ᵤ u
  TmEqThunkSubst : Δ ⊢ t ∷ X → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Thunk t [ γ ]ₑ ≡ⱼ Thunk (t [ γ ]ₑ) ∷ U X [ γ ]ₑ
  TmEqForceSubst : Δ ⊢ X → Δ ⊢ a ∷ U X → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Force a [ γ ]ₑ ≡ⱼ Force (a [ γ ]ₑ) ∷ X [ γ ]ₑ
  TmEqFreeSubst : Δ ⊢ A ∈ᵤ u → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Free n A [ γ ]ₑ ≡ⱼ Free n (A [ γ ]ₑ) ∈ᵤ u
  TmEqRetSubst : Δ ⊢ a ∷ A → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Ret n a [ γ ]ₑ ≡ⱼ Ret n (a [ γ ]ₑ) ∷ Free n A [ γ ]ₑ
  TmEqBindSubst : Δ ⊢ A → Δ ⊢ X → Δ ⊢ t ∷ Free n A → Δ ⊢ k ∷ Cont A X → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Bind n A X t k [ γ ]ₑ ≡ⱼ Bind n (A [ γ ]ₑ) (X [ γ ]ₑ) (t [ γ ]ₑ) (k [ γ ]ₑ) ∷ X [ γ ]ₑ
  TmEqSubstSubst :  Ξ ⊢ a ∷ A → Δ ⊢ δ ⇒ Ξ → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ a [ δ ]ₑ [ γ ]ₑ ≡ⱼ a [ δ ∘ γ ]ₑ ∷ A [  δ ∘ γ ]ₑ
  TmEqUSubst : Γ ⊢ γ ⇒ Δ
    → Γ ⊢ Univ {s} u [ γ ]ₑ ≡ⱼ Univ u ∷ Univ (lsuc u)
---- β rules
  TmEqPiBeta : Γ ⊢ A → Γ ◁ A ⊢ b ∷ B → Γ ⊢ a ∷ A
    → Γ ⊢ (Lam π b) ∙[ π ] a ≡ⱼ b [ idₛ ◀ a ]ₑ ∷ B [ idₛ ◀ a ]ₑ
  TmEqFst₁Beta : Γ ⊢ a ∷ A
    → Γ ⊢ Fst (Tuple₁ a) ≡ⱼ a ∷ A
  TmEqSnd₁Beta : Γ ⊢ a ∷ A
    → Γ ⊢ Snd (Tuple₁ a) ≡ⱼ Tuple₀ ∷ Sig₀
  TmEqFstBeta : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ a ∷ A → Γ ⊢ b ∷ B [ idₛ ◀ a ]ₑ
    → Γ ⊢ Fst (Pair a b) ≡ⱼ a ∷ A
  TmEqSndBeta : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ a ∷ A → Γ ⊢ b ∷ B [ idₛ ◀ a ]ₑ
    → Γ ⊢ Snd (Pair a b) ≡ⱼ b ∷ B [ idₛ ◀ a ]ₑ
  TmEqIdBeta : Γ ⊢ A ∈ᵤ u₁ → Γ ⊢ a ∷ A
    → Γ ⊢ P ∷ Motive A a u₂ → Γ ⊢ d ∷ P ∙[ object ] a ∙[ object ] Refl
    → Γ ⊢ J A a a P d Refl ≡ⱼ d ∷ P ∙[ object ] a ∙[ object ] Refl
  TmEqNatElimZero : Γ ◁ Nat ⊢ A → Γ ⊢ a ∷ A [ idₛ ◀ Zero ]ₑ
    → Γ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ
    -- -----------------
    → Γ ⊢ NatElim A a b Zero ≡ⱼ a ∷ A [ idₛ ◀ Zero ]ₑ
  TmEqNatElimSucc : Γ ◁ Nat ⊢ A → Γ ⊢ a ∷ A [ idₛ ◀ Zero ]ₑ
    → Γ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ
    → Γ ⊢ c ∷ Nat
    -- -----------------
    → Γ ⊢ NatElim A a b (Succ c) ≡ⱼ b [ idₛ ◀ c ◀ NatElim A a b c ]ₑ ∷ A [ idₛ ◀ (Succ c) ]ₑ
  TmEqSpliceBeta : Γ ⊢ r ∷ A → Γ ⊢ Splice (Quote r) ≡ⱼ r ∷ A
  TmEqForceBeta : Γ ⊢ t ∷ X → Γ ⊢ Force (Thunk t) ≡ⱼ t ∷ X
  TmEqBindBeta : Γ ⊢ A → Γ ⊢ X → Γ ⊢ a ∷ A → Γ ⊢ k ∷ Cont A X
    → Γ ⊢ Bind n A X (Ret n a) k ≡ⱼ k ∙[ computation ] a ∷ X
---- η
  TmEqUEta : Γ ⊢ X → Γ ⊢ a ∷ U X → Γ ⊢ a ≡ⱼ Thunk (Force a) ∷ U X
  TmEqSig₁Eta : Γ ⊢ A → Γ ⊢ p ∷ Sig₁ A
    → Γ ⊢ p ≡ⱼ Tuple₁ (Fst p) ∷ Sig₁ A
  TmEqSigmaEta : Γ ⊢ A → Γ ◁ A ⊢ B → Γ ⊢ p ∷ Sigma A B
    → Γ ⊢ p ≡ⱼ Pair (Fst p) (Snd p) ∷ Sigma A B
  TmEqPiEta : Γ ⊢ f ∷ Pi π A B
    → Γ ⊢ f ≡ⱼ Lam π ((f [ drop 1 ]ₑ) ∙[ π ] Var 0) ∷ Pi π A B

open _⊢_≡ⱼ_∷_

data _⊢_≡ⱼ_⇒_ where
---- Eq
  SbEqSym : Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
    → Γ ⊢ γ₂ ≡ⱼ γ₁ ⇒ Δ
  SbEqTrans : Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Γ ⊢ γ₂ ≡ⱼ γ₃ ⇒ Δ
    → Γ ⊢ γ₁ ≡ⱼ γ₃ ⇒ Δ
---- congruence
  SbEqExt : Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ → Δ ⊢ A → Γ ⊢ a ≡ⱼ b ∷ A [ γ₁ ]ₑ
    → Γ ⊢ γ₁ ◀ a ≡ⱼ γ₂ ◀ b  ⇒ Δ ◁ A
  SbEqComp : Δ ⊢ δ₁ ≡ⱼ δ₂ ⇒ Ξ → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ
    → Γ ⊢ δ₁ ∘ γ₁ ≡ⱼ δ₂ ∘ γ₂ ⇒ Ξ
  SbEqConv : Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ₁ → ⊢ Δ₁ ≡ⱼ Δ₂
    → Γ ⊢ γ₁ ≡ⱼ γ₂ ⇒ Δ₂
---- Computation
  SbEqCompAssoc : Ξ ⊢ ξ ⇒ Θ → Δ ⊢ δ ⇒ Ξ → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ ξ ∘ δ ∘ γ ≡ⱼ ξ ∘ (δ ∘ γ) ⇒ Θ
  SbEqIdₗ : Δ ⊢ idₛ ⇒ Ξ → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ idₛ ∘ γ ≡ⱼ γ ⇒ Ξ
  SbEqIdᵣ : Δ ⊢ γ ⇒ Ξ → Γ ⊢ idₛ ⇒ Δ
    → Γ ⊢ γ ∘ idₛ ≡ⱼ γ ⇒ Ξ
  SbEqExtVar : Γ ⊢ Var {ι} 0 ∷ A
    →  Γ ⊢ drop 1 ◀ Var {ι} 0 ≡ⱼ idₛ  ⇒ Γ
  SbEqDropExt : Δ ⊢ drop 1 ⇒ Ξ → Γ ⊢ γ ◀ a ⇒ Δ
    → Γ ⊢ drop 1 ∘ γ ◀ a ≡ⱼ γ ⇒ Ξ
  SbEqDropComp : Δ ⊢ drop x ⇒ Ξ → Γ ⊢ drop 1 ⇒ Δ
    → Γ ⊢ drop x ∘ drop 1 ≡ⱼ drop (1 + x)  ⇒ Ξ
  SbEqExtComp : Δ ⊢ δ ◀ a ⇒ Ξ → Γ ⊢ γ ⇒ Δ
    → Γ ⊢ δ ◀ a ∘ γ ≡ⱼ(δ ∘ γ) ◀ a [ γ ]ₑ  ⇒ Ξ
open _⊢_≡ⱼ_⇒_
