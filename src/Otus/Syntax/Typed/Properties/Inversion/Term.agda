{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Typed.Properties.Inversion.Term where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Syntax.Typed.Base
open import Otus.Syntax.Typed.Presupposition.Fund
open import Otus.Syntax.Typed.Presupposition.Erase
import Otus.Syntax.Typed.Presupposition.Inversion.Term as P
import Otus.Syntax.Typed.Presupposition.Base as P

open import Otus.Syntax.Typed.Cumulativity

open PropositionalEq hiding (J)
open Sum
open Product

record VarExistence ( Γ : Context ) ( x : ℕ ) : Set where
  constructor varExist
  field
    Γ' : Context
    A : Type
    Γ'⊢A : Γ' ⊢ A
    Γ⊢dropSX⇒Γ' : Γ ⊢ drop (suc x) ⇒ Γ'
    Γ⊢dropX⇒Γ'◁A : Γ ⊢ drop x ⇒ Γ' ◁ A

private
  variable
    x : ℕ
    u u₁ : Universe
    Γ : Context
    A B T : Type
    a b c : Term

private
  eraseConversion : Conversion (P._⊢_≡ⱼ_ Γ) A B → Conversion (_⊢_≡ⱼ_ Γ) A B
  eraseConversion = mapConversion (λ X → X) (λ eq → equal (tyEqErase eq)) (λ u → raise)

piTmInversion : Γ ⊢ Pi A B ∷ T → Γ ⊢ A × Γ ◁ A ⊢ B
piTmInversion Γ⊢PiAB∷T with P.piTmInversion (tmFund Γ⊢PiAB∷T)
...| Γ⊢A , Γ◁A⊢B = tyErase Γ⊢A , tyErase Γ◁A⊢B

varTmInversion : Γ ⊢ Var x ∷ T
  → Σ[ inv ∈ VarExistence Γ x ]
    Conversion (_⊢_≡ⱼ_ Γ) (VarExistence.A inv [ drop (suc x) ]ₑ) T
varTmInversion Γ⊢VarX∷T with P.varTmInversion (tmFund Γ⊢VarX∷T)
...| P.varExist Δ A Δ⊢A Γ⊢dropSX⇒Δ Γ⊢dropX⇒Δ◁A , A[dropSX]⇒T =
  varExist Δ A (tyErase Δ⊢A) (sbErase Γ⊢dropSX⇒Δ) (sbErase Γ⊢dropX⇒Δ◁A) , eraseConversion A[dropSX]⇒T

sig₀TmInversion : Γ ⊢ Sig₀ ∷ T → Conversion (_⊢_≡ⱼ_ Γ) (Univ univ₀) T
sig₀TmInversion t = eraseConversion (P.sig₀TmInversion (tmFund t))

tuple₀TmInversion : Γ ⊢ Tuple₀ ∷ T → Conversion (_⊢_≡ⱼ_ Γ) Sig₀ T
tuple₀TmInversion t = eraseConversion (P.tuple₀TmInversion (tmFund t))

sig₁TmInversion : Γ ⊢ Sig₁ A ∷ T → Γ ⊢ A
sig₁TmInversion t = tyErase (P.sig₁TmInversion (tmFund t))

sigmaTmInversion : Γ ⊢ Sigma A B ∷ T → Γ ⊢ A × Γ ◁ A ⊢ B
sigmaTmInversion t = let D , C = P.sigmaTmInversion (tmFund t) in tyErase D , tyErase C

tuple₁TmInversion : Γ ⊢ Tuple₁ a ∷ T → Σ[ A ∈ Type ] (Γ ⊢ a ∷ A) × Conversion (_⊢_≡ⱼ_ Γ) (Sig₁ A) T
tuple₁TmInversion t = let A , x , steps = P.tuple₁TmInversion (tmFund t)
  in A , tmErase x , eraseConversion steps

pairTmInversion : Γ ⊢ Pair a b ∷ T →
  Σ[ A ∈ Type ] Σ[ B ∈ Type ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
  (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ B [ idₛ ◀ a ]ₑ) × Conversion (_⊢_≡ⱼ_ Γ) (Sigma A B) T
pairTmInversion t = let D , C , A , B , x , y , steps = P.pairTmInversion (tmFund t)
  in D , C , tyErase A , tyErase B , tmErase x , tmErase y , eraseConversion steps

fstTmInversion : Γ ⊢ Fst a ∷ T →
  (Σ[ A ∈ Type ] (Γ ⊢ A) × (Γ ⊢ a ∷ Sig₁ A) × Conversion (_⊢_≡ⱼ_ Γ) A T) ⊎
  (Σ[ A ∈ Type ] Σ[ B ∈ Type ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
    (Γ ⊢ a ∷ Sigma A B) × Conversion (_⊢_≡ⱼ_ Γ) A T)
fstTmInversion t with P.fstTmInversion (tmFund t)
... | inj₁ (D , A , p , h) = inj₁ (D , tyErase A , tmErase p , eraseConversion h)
... | inj₂ (D , C , A , B , p , h) = inj₂ (D , C , tyErase A , tyErase B , tmErase p , eraseConversion h)

sndTmInversion : Γ ⊢ Snd a ∷ T →
  (Σ[ A ∈ Type ] (Γ ⊢ A) × (Γ ⊢ a ∷ Sig₁ A) × Conversion (_⊢_≡ⱼ_ Γ) Sig₀ T) ⊎
  (Σ[ A ∈ Type ] Σ[ B ∈ Type ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
    (Γ ⊢ a ∷ Sigma A B) × Conversion (_⊢_≡ⱼ_ Γ) (B [ idₛ ◀ Fst a ]ₑ) T)
sndTmInversion t with P.sndTmInversion (tmFund t)
... | inj₁ (D , A , p , h) = inj₁ (D , tyErase A , tmErase p , eraseConversion h)
... | inj₂ (D , C , A , B , p , h) = inj₂ (D , C , tyErase A , tyErase B , tmErase p , eraseConversion h)

idTmInversion : Γ ⊢ Id A a b ∷ T → (Γ ⊢ A) × (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ A)
idTmInversion t = let Γ⊢A , Γ⊢a , Γ⊢b = P.idTmInversion (tmFund t)
  in tyErase Γ⊢A , tmErase Γ⊢a , tmErase Γ⊢b

reflTmInversion : Γ ⊢ Refl ∷ T →
  Σ[ A ∈ Type ] Σ[ a ∈ Term ] (Γ ⊢ a ∷ A) × Conversion (_⊢_≡ⱼ_ Γ) (Id A a a) T
reflTmInversion t = let A , a , Γ⊢a , steps = P.reflTmInversion (tmFund t)
  in A , a , tmErase Γ⊢a , eraseConversion steps

jTmInversion : ∀ {P d p} → Γ ⊢ J A a b P d p ∷ T →
  Σ[ i ∈ Universe ] Σ[ j ∈ Universe ]
    (Γ ⊢ A ∈ᵤ i) × (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ A) × (Γ ⊢ P ∷ Motive A a j) ×
    (Γ ⊢ d ∷ P ∙ a ∙ Refl) × (Γ ⊢ p ∷ Id A a b) × Conversion (_⊢_≡ⱼ_ Γ) (P ∙ b ∙ p) T
jTmInversion t = let
    i , j , A , a , b , P , d , p , steps = P.jTmInversion (tmFund t)
  in i , j , tmErase A , tmErase a , tmErase b , tmErase P , tmErase d , tmErase p , eraseConversion steps

succTmInversion : Γ ⊢ Succ a ∷ T → Γ ⊢ a ∷ Nat × Conversion (_⊢_≡ⱼ_ Γ) Nat T
succTmInversion Γ⊢Sa∷T with P.succTmInversion (tmFund Γ⊢Sa∷T)
...| Γ⊢a∷Nat , Nat⇒T = tmErase Γ⊢a∷Nat , eraseConversion Nat⇒T

natElimTmInversion : Γ ⊢ NatElim A a b c ∷ T
    → (Γ ◁ Nat ⊢ A) ×
      (Γ ⊢ a ∷ A [ idₛ ◀ Zero ]ₑ) ×
      (Γ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ) ×
      (Γ ⊢ c ∷ Nat) × Conversion (_⊢_≡ⱼ_ Γ) (A [ idₛ ◀ c ]ₑ) T
natElimTmInversion Γ⊢elim∷T with P.natElimTmInversion (tmFund Γ⊢elim∷T)
...| Γ◁ℕ⊢A , Γ⊢a∷A[id◀Z] , Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] , Γ⊢c∷Nat , Ac⇒T =
  tyErase Γ◁ℕ⊢A , tmErase Γ⊢a∷A[id◀Z] , tmErase Γ◁ℕ◁A⊢b∷A[drop2◀SVar1] , tmErase Γ⊢c∷Nat , eraseConversion Ac⇒T
