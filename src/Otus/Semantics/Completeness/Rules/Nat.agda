{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Rules.Nat where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.Semantics.Completeness.Validity
open import Otus.Semantics.Completeness.Rules.Subst

open Related
open Product
open PropositionalEq

private
  variable
    Γ : Context
    ρ θ : Env
    A B a b c d : Term
    t s v w : Value
    u : Universe

natTypes : ρ ∣ θ ⊨[ univ₀ ] Nat ≡ Nat
natTypes = related ETmNat ETmNat Layer.PERUnivNat

natEnv : ∀ {Γ ρ θ v w} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → v ~ w ∈ ⟦Nat⟧ → (ρ ++ v) ~ (θ ++ w) ∈ ⟦Ctx⟧ (Γ ◁ Nat)
natEnv env = PEREnvExt env (pack natTypes)

atNat : ∀ {u ρ θ a b} → ρ ∣ θ ⊨[ u ] a ≡ b ∷ Nat → Related (⟦ a ⟧ ρ ⇝_) (⟦ b ⟧ θ ⇝_) PERNat
atNat {θ = θ} (atType ty tm) = related (runₗ tm) (runᵣ tm) (retypeₗ ty (natTypes {θ = θ}) (result tm))

validZero : Γ ⊨ Zero ≡ Zero ∷ Nat
validZero = univ₀ , λ env → atType natTypes (related ETmZero ETmZero PERZero)

validSucc : Γ ⊨ a ≡ b ∷ Nat → Γ ⊨ Succ a ≡ Succ b ∷ Nat
validSucc (_ , p) = univ₀ , λ env → let t = atNat (p env)
  in atType natTypes (related (ETmSucc (runₗ t)) (ETmSucc (runᵣ t)) (PERSuc (result t)))

validNatEta : Γ ⊨ c ≡ c ∷ Nat → Γ ⊨ NatElim Nat Zero (Succ (Var 0)) c ≡ c ∷ Nat
validNatEta (_ , p) = univ₀ , λ env → let
    t = atNat (p env)
    v , elim , eq = natEtaEval (result t)
  in atType natTypes (related (ETmNatElim ETmZero (runₗ t) elim) (runᵣ t) eq)

-- Work with evaluated closures so the same induction covers substituted motives.
module Elimination (u : Universe) (E F : Closure) (z z′ : Value) (e f : Closure)
  (motive : ∀ {v w} → v ~ w ∈ ⟦Nat⟧ → Related (⟦ E ⟧⇐ [ v ]ₐ ⇝_) (⟦ F ⟧⇐ [ w ]ₐ ⇝_) (PERUniv u))
  (base : z ~ z′ ∈ᵣ At.El u (result (motive PERZero)))
  (step : ∀ {v w i j} (p : v ~ w ∈ ⟦Nat⟧) → i ~ j ∈ᵣ At.El u (result (motive p)) →
    Related (⟦ e ⟧⇐ [ v ,, i ]ₐ ⇝_) (⟦ f ⟧⇐ [ w ,, j ]ₐ ⇝_) (At.El u (result (motive (PERSuc p))))) where

  elimNe : ∀ {n m} → n ~ m ∈ Ne → NNatElim E z e n ~ NNatElim F z′ f m ∈ Ne
  elimNe n x = let
        var = PERNatRefl (λ k → _ , RbNVar {y = x} , RbNVar)
        U = motive var
        W = motive (PERSuc var)
        V = motive PERZero
        ih = Readback.reflectNe u (result U) (λ k → _ , RbNVar {y = suc x} , RbNVar)
        s = step var ih
        A , Aₗ , Aᵣ = Readback.readType u (result U) (suc x)
        a , aₗ , aᵣ = Readback.readTerm u (result V) base x
        b , bₗ , bᵣ = Readback.readTerm u (result W) (result s) (suc (suc x))
        c , cₗ , cᵣ = n x
      in readNatElim A a b c ,
        RbNNatElim (runₗ U) Aₗ (runₗ V) aₗ (runₗ W) (runₗ s) bₗ cₗ ,
        RbNNatElim (runᵣ U) Aᵣ (runᵣ V) aᵣ (runᵣ W) (runᵣ s) bᵣ cᵣ

  elim : (p : v ~ w ∈ ⟦Nat⟧) → Related (NatElim⟨ E ∣ z ∣ e ∣ v ⟩⇝_) (NatElim⟨ F ∣ z′ ∣ f ∣ w ⟩⇝_)
    (At.El u (result (motive p)))
  elim PERZero = related ENatElimZero ENatElimZero base
  elim (PERSuc v~w) = let
      related recₗ recᵣ ih~ih′ = elim v~w
      related stepₗ stepᵣ succ~succ′ = step v~w ih~ih′
    in related (ENatElimSucc recₗ stepₗ) (ENatElimSucc recᵣ stepᵣ) succ~succ′
  elim (PERNatRefl n~m) = let
      related ⟦E⟧⇝T ⟦F⟧⇝U T~U = motive (PERNatRefl n~m)
    in related (ENatElimN ⟦E⟧⇝T) (ENatElimN ⟦F⟧⇝U) (Readback.reflectNe u T~U (elimNe n~m))

module Cases {Γ : Context} {u k l : Universe} {A A′ a a′ b b′ : Term} {ρ θ : Env}
  (dom : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ (Γ ◁ Nat) → ρ ∣ θ ⊨[ u ] A ≡ A′)
  (z : ρ ∣ θ ⊨[ k ] a ≡ a′ ∷ A [ idₛ ◀ Zero ]ₑ)
  (s : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ (Γ ◁ Nat ◁ A) → ρ ∣ θ ⊨[ l ] b ≡ b′ ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ)
  (env : ρ ~ θ ∈ ⟦Ctx⟧ Γ) where

  family : v ~ w ∈ ⟦Nat⟧ → ρ ++ v ∣ θ ++ w ⊨[ u ] A ≡ A′
  family p = dom (natEnv env p)

  motive : v ~ w ∈ ⟦Nat⟧ → Related (⟦ ⟨ A ⟩ ρ ⟧⇐ [ v ]ₐ ⇝_) (⟦ ⟨ A′ ⟩ θ ⟧⇐ [ w ]ₐ ⇝_) (PERUniv u)
  motive p = let m = family p in related (EClosure₁ (runₗ m)) (EClosure₁ (runᵣ m)) (result m)

  base : left (terms z) ~ right (terms z) ∈ᵣ At.El u (result (motive PERZero))
  base = retypeₗ (types z) (underSb (ESbExt ESbId ETmZero) (ESbExt ESbId ETmZero) (family PERZero)) (result (terms z))

  step : ∀ {v w i j} (p : v ~ w ∈ ⟦Nat⟧) → i ~ j ∈ᵣ At.El u (result (motive p)) →
    Related (⟦ ⟨ b ⟩ ρ ⟧⇐ [ v ,, i ]ₐ ⇝_) (⟦ ⟨ b′ ⟩ θ ⟧⇐ [ w ,, j ]ₐ ⇝_)
            (At.El u (result (motive (PERSuc p))))
  step {v} {w} {i} {j} p q = let
      e = natEnv env p
      aa = leftTypes dom e
      atType ty tm = s (PEREnvExt e (pack aa) (retypeₗ (family p) aa q))
      sub : ∀ {ρ v i} → ⟦ drop 2 ◀ Succ (Var 1) ⟧ˢ ρ ++ v ++ i ⇝ ρ ++ VSucc v
      sub = ESbExt (ESbDropₛ (ESbDropₛ ESbId)) (ETmSucc (ETmVarˢ ETmVarᶻ _))
    in related (EClosure₂ (runₗ tm)) (EClosure₂ (runᵣ tm))
               (retypeₗ ty (underSb sub (sub {i = j}) (family (PERSuc p))) (result tm))

  open Elimination u (⟨ A ⟩ ρ) (⟨ A′ ⟩ θ) (left (terms z)) (right (terms z)) (⟨ b ⟩ ρ) (⟨ b′ ⟩ θ)
    motive base step public

validNatElim : ∀ {A′ a′ b′ c′} → Γ ◁ Nat ⊨ A ≡ A′ →
  Γ ⊨ a ≡ a′ ∷ A [ idₛ ◀ Zero ]ₑ →
  Γ ◁ Nat ◁ A ⊨ b ≡ b′ ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ → Γ ⊨ c ≡ c′ ∷ Nat →
  Γ ⊨ NatElim A a b c ≡ NatElim A′ a′ b′ c′ ∷ A [ idₛ ◀ c ]ₑ
validNatElim (u , Γ◁ℕ⊨A≡A′) (_ , Γ⊨base) (_ , Γ◁ℕ◁A⊨step) arg@(_ , Γ⊨c≡c′∷Nat) = u , λ ρ~θ → let
    base = Γ⊨base ρ~θ
    module C = Cases Γ◁ℕ⊨A≡A′ base Γ◁ℕ◁A⊨step ρ~θ
    related ⟦c⟧ρ⇝v ⟦c′⟧θ⇝w v~w = atNat (Γ⊨c≡c′∷Nat ρ~θ)
    related ⟦c⟧ρ⇝v′ ⟦c⟧θ⇝w′ v′~w′ = atNat (proj₂ (validTrans arg (validSym arg)) ρ~θ)
    Ac~A′c′ = underSb (ESbExt ESbId ⟦c⟧ρ⇝v) (ESbExt ESbId ⟦c′⟧θ⇝w) (C.family v~w)
    Ac~Ac = underSb (ESbExt ESbId ⟦c⟧ρ⇝v′) (ESbExt ESbId ⟦c⟧θ⇝w′) (leftTypes Γ◁ℕ⊨A≡A′ (natEnv ρ~θ v′~w′))
    related elimₗ elimᵣ resultₗ~resultᵣ = C.elim v~w
  in atType Ac~Ac (related (ETmNatElim (runₗ (terms base)) ⟦c⟧ρ⇝v elimₗ)
                           (ETmNatElim (runᵣ (terms base)) ⟦c′⟧θ⇝w elimᵣ)
                           (retypeₗ Ac~A′c′ Ac~Ac resultₗ~resultᵣ))

natBetaZero : Γ ◁ Nat ⊨ A ≡ A → Γ ⊨ a ≡ a ∷ A [ idₛ ◀ Zero ]ₑ →
  Γ ◁ Nat ◁ A ⊨ b ≡ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ →
  Γ ⊨ NatElim A a b Zero ≡ a ∷ A [ idₛ ◀ Zero ]ₑ
natBetaZero dom z s = mapRight beta (validNatElim dom z s validZero)
  where
    beta : ∀ {A a b ρ t} → ⟦ NatElim A a b Zero ⟧ ρ ⇝ t → ⟦ a ⟧ ρ ⇝ t
    beta (ETmNatElim a ETmZero ENatElimZero) = a

natBetaSucc : Γ ◁ Nat ⊨ A ≡ A → Γ ⊨ a ≡ a ∷ A [ idₛ ◀ Zero ]ₑ →
  Γ ◁ Nat ◁ A ⊨ b ≡ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ → Γ ⊨ c ≡ c ∷ Nat →
  Γ ⊨ NatElim A a b (Succ c) ≡ b [ idₛ ◀ c ◀ NatElim A a b c ]ₑ ∷ A [ idₛ ◀ Succ c ]ₑ
natBetaSucc dom z s n = mapRight beta (validNatElim dom z s (validSucc n))
  where
    beta : ∀ {A a b c ρ t} → ⟦ NatElim A a b (Succ c) ⟧ ρ ⇝ t → ⟦ b [ idₛ ◀ c ◀ NatElim A a b c ]ₑ ⟧ ρ ⇝ t
    beta (ETmNatElim a (ETmSucc c) (ENatElimSucc ih (EClosure₂ b))) =
      ETmSubst (ESbExt (ESbExt ESbId c) (ETmNatElim a c ih)) b
