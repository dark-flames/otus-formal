{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Normal.Properties.Quote where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal.Domain
open import Otus.Semantics.Normal.Eval
open import Otus.Semantics.Normal.Quote
open import Otus.Semantics.Normal.Properties.Eval

open PropositionalEq hiding (J)
open Product
open Function


private
  variable
    l : Universe
    x y : ℕ
    a₁ a₂ : Term
    t₁ t₂ : Value
    n₁ n₂ : Neutral
    p₁ p₂ : Normal

quoteCong : p₁ ≡ p₂ → x ≡ y
    → ⌈ p₁ ⌉ x ≡ᵣ a₁ → ⌈ p₂ ⌉ y ≡ᵣ a₂ 
    → a₁ ≡ a₂
quoteNeCong : n₁ ≡ n₂ → x ≡ y
    → ⌈ n₁ ⌉ⁿ x ≡ᵣ a₁ → ⌈ n₂ ⌉ⁿ y ≡ᵣ a₂ 
    → a₁ ≡ a₂
quoteTyCong : t₁ ≡ t₂ → x ≡ y
    → ⌈ t₁ ⌉ᵗʸ x ≡ᵣ a₁ → ⌈ t₂ ⌉ᵗʸ y ≡ᵣ a₂ 
    → a₁ ≡ a₂

-- quoteCong : p₁ ≡ p₂ → x ≡ y
--     → ⌈ p₁ ⌉ x ≡ᵣ a₁ → ⌈ p₂ ⌉ y ≡ᵣ a₂ 
--     → a₁ ≡ a₂
quoteCong refl refl (RbLam p₁ q₁ r₁) (RbLam p₂ q₂ r₂) = let
    pEq = appCong refl refl p₁ p₂
    CEq = evalClosureCong refl refl q₁ q₂
  in cong Lam (quoteCong (cong₂ ↓_∷_ pEq CEq) refl r₁ r₂)
quoteCong refl refl RbTuple₀ RbTuple₀ = refl
quoteCong refl refl (RbN₀ n) (RbN₀ m) = quoteNeCong refl refl n m
quoteCong refl refl (RbTuple₁ l a) (RbTuple₁ r b) =
  cong Tuple₁ (quoteCong (cong₂ ↓_∷_ (proj₁ (splitCong refl l r)) refl) refl a b)
quoteCong refl refl (RbPair l L a b) (RbPair r R c d) = let
    x , y = splitCong refl l r
    U = evalClosureCong refl (cong [_]ₐ x) L R
  in cong₂ Pair (quoteCong (cong₂ ↓_∷_ x refl) refl a c) (quoteCong (cong₂ ↓_∷_ y U) refl b d)
quoteCong refl refl RbRefl RbRefl = refl
quoteCong refl refl (RbNId n) (RbNId m) = quoteNeCong refl refl n m
quoteCong refl refl RbZero RbZero = refl
quoteCong refl refl (RbSucc p₁) (RbSucc p₂) = 
  cong Succ (quoteCong refl refl p₁ p₂)
quoteCong refl refl (RbNNat p₁) (RbNNat p₂) = 
  quoteNeCong refl refl p₁ p₂
quoteCong refl refl (RbNe p) (RbNe q) = quoteNeCong refl refl p q
quoteCong refl refl (RbTy p₁) (RbTy p₂) = 
  quoteTyCong refl refl p₁ p₂

-- quoteNeCong : n₁ ≡ n₂ → x ≡ y
--     → ⌈ n₁ ⌉ⁿ x ≡ᵣ a₁ → ⌈ n₂ ⌉ⁿ y ≡ᵣ a₂ 
--     → a₁ ≡ a₂
quoteNeCong refl refl (RbNFst n) (RbNFst m) = cong Fst (quoteNeCong refl refl n m)
quoteNeCong refl refl (RbNSnd n) (RbNSnd m) = cong Snd (quoteNeCong refl refl n m)
quoteNeCong refl refl RbNVar RbNVar = refl
quoteNeCong refl refl (RbNApp p₁ q₁) (RbNApp p₂ q₂) = 
  cong₂ _∙_ (quoteNeCong refl refl p₁ p₂) (quoteCong refl refl q₁ q₂)
quoteNeCong refl refl (RbNJ I (RbMotive l r B) d n) (RbNJ I′ (RbMotive l′ r′ B′) d′ m)
  with quoteTyCong refl refl I I′
... | refl = let
    fn = appCong refl refl l l′
    result = appCong fn refl r r′
    motive = cong (λ X → Lam (Lam X)) (quoteTyCong result refl B B′)
  in cong₃ (J _ _ _) motive (quoteCong refl refl d d′) (quoteNeCong refl refl n m)
quoteNeCong refl refl (RbNNatElim p₁ q₁ r₁ s₁ t₁ u₁ v₁ w₁) (RbNNatElim p₂ q₂ r₂ s₂ t₂ u₂ v₂ w₂) = let
    UxEq = evalClosureCong refl refl p₁ p₂
    U0Eq = evalClosureCong refl refl r₁ r₂
    argEq = cong₂ [_,,_]ₐ refl (cong₂ ↑_∷_ refl UxEq)
    uEq = evalClosureCong refl argEq u₁ u₂
    USEq = evalClosureCong refl refl t₁ t₂
    A₁≡A₂ = quoteTyCong UxEq refl q₁ q₂
    a₁≡a₂ = quoteCong (cong₂ ↓_∷_ refl U0Eq) refl s₁ s₂
    b₁≡b₂ = quoteCong (cong₂ ↓_∷_ uEq USEq) refl v₁ v₂
    c₁≡c₂ = quoteNeCong refl refl w₁ w₂
  in cong₄ NatElim A₁≡A₂ a₁≡a₂ b₁≡b₂ c₁≡c₂

-- quoteTyCong : t₁ ≡ t₂ → x ≡ y
--     → ⌈ t₁ ⌉ᵗʸ x ≡ᵣ a₁ → ⌈ t₂ ⌉ᵗʸ y ≡ᵣ a₂ 
--     → a₁ ≡ a₂
quoteTyCong refl refl (RbNTy p₁) (RbNTy p₂) = 
  quoteNeCong refl refl p₁ p₂
quoteTyCong refl refl RbSig₀ RbSig₀ = refl
quoteTyCong refl refl (RbSig₁ l) (RbSig₁ r) = cong Sig₁ (quoteTyCong refl refl l r)
quoteTyCong refl refl (RbSigma a l b) (RbSigma c r d) =
  cong₂ Sigma (quoteTyCong refl refl a c) (quoteTyCong (evalClosureCong refl refl l r) refl b d)
quoteTyCong refl refl (RbPi p₁ q₁ r₁) (RbPi p₂ q₂ r₂) = let
    UEq = evalClosureCong refl refl q₁ q₂
  in cong₂ Pi (quoteTyCong refl refl p₁ p₂)
              (quoteTyCong UEq refl r₁ r₂)
quoteTyCong refl refl (RbId A a b) (RbId A′ a′ b′) =
  cong₃ Id (quoteTyCong refl refl A A′) (quoteCong refl refl a a′) (quoteCong refl refl b b′)
quoteTyCong refl refl RbNat RbNat = refl
quoteTyCong refl refl RbUniv RbUniv = refl


quoteNeConv : a₁ ≡ a₂ → ⌈ n₁ ⌉ⁿ x ≡ᵣ a₁ → ⌈ n₁ ⌉ⁿ x ≡ᵣ a₂
quoteNeConv refl = id

quoteNfConv : a₁ ≡ a₂ → ⌈ p₁ ⌉ x ≡ᵣ a₁ → ⌈ p₁ ⌉ x ≡ᵣ a₂
quoteNfConv refl = id
