{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Properties.Inversion.Term where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Fund
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Erase
import Otus.TwoLevel.Syntax.Typed.Presupposition.Inversion.Term as P
import Otus.TwoLevel.Syntax.Typed.Presupposition.Base as P

open import Otus.TwoLevel.Syntax.Typed.Cumulativity

open PropositionalEq hiding (J)
open Sum
open Product

record VarExistence ( Γ : Context ) ( x : ℕ ) (ι : Stage) : Set where
  constructor varExist
  field
    Γ' : Context
    A : Entry ι
    Γ'⊢A : Γ' ⊢ A
    Γ⊢dropSX⇒Γ' : Γ ⊢ drop (suc x) ⇒ Γ'
    Γ⊢dropX⇒Γ'◁A : Γ ⊢ drop x ⇒ Γ' ◁ A

private
  variable
    ι : Stage
    π : Arrow _ _
    x : ℕ
    u u₁ : Universe
    Γ : Context
    A B T : Tm _
    a b c : Tm _

private
  eraseConversion : Conversion (P._⊢_≡ⱼ_ Γ) A B → Conversion (_⊢_≡ⱼ_ Γ) A B
  eraseConversion = mapConversion (λ X → X) (λ eq → equal (tyEqErase eq)) (λ u → raise)

piTmInversion : Γ ⊢ Pi π A B ∷ T → Γ ⊢ A × Γ ◁ A ⊢ B
piTmInversion Γ⊢PiAB∷T with P.piTmInversion (tmFund Γ⊢PiAB∷T)
...| Γ⊢A , Γ◁A⊢B = tyErase Γ⊢A , tyErase Γ◁A⊢B

varTmInversion : Γ ⊢ Var {ι} x ∷ T
  → Σ[ inv ∈ VarExistence Γ x ι ]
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

tuple₁TmInversion : Γ ⊢ Tuple₁ a ∷ T → Σ[ A ∈ Entry ι ] (Γ ⊢ a ∷ A) × Conversion (_⊢_≡ⱼ_ Γ) (Sig₁ A) T
tuple₁TmInversion t = let A , x , steps = P.tuple₁TmInversion (tmFund t)
  in A , tmErase x , eraseConversion steps

pairTmInversion : Γ ⊢ Pair a b ∷ T →
  Σ[ A ∈ Entry ι ] Σ[ B ∈ Entry ι ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
  (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ B [ idₛ ◀ a ]ₑ) × Conversion (_⊢_≡ⱼ_ Γ) (Sigma A B) T
pairTmInversion t = let D , C , A , B , x , y , steps = P.pairTmInversion (tmFund t)
  in D , C , tyErase A , tyErase B , tmErase x , tmErase y , eraseConversion steps

fstTmInversion : Γ ⊢ Fst a ∷ T →
  (Σ[ A ∈ Entry ι ] (Γ ⊢ A) × (Γ ⊢ a ∷ Sig₁ A) × Conversion (_⊢_≡ⱼ_ Γ) A T) ⊎
  (Σ[ A ∈ Entry ι ] Σ[ B ∈ Entry ι ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
    (Γ ⊢ a ∷ Sigma A B) × Conversion (_⊢_≡ⱼ_ Γ) A T)
fstTmInversion t with P.fstTmInversion (tmFund t)
... | inj₁ (D , A , p , h) = inj₁ (D , tyErase A , tmErase p , eraseConversion h)
... | inj₂ (D , C , A , B , p , h) = inj₂ (D , C , tyErase A , tyErase B , tmErase p , eraseConversion h)

sndTmInversion : Γ ⊢ Snd a ∷ T →
  (Σ[ A ∈ Entry ι ] (Γ ⊢ A) × (Γ ⊢ a ∷ Sig₁ A) × Conversion (_⊢_≡ⱼ_ Γ) Sig₀ T) ⊎
  (Σ[ A ∈ Entry ι ] Σ[ B ∈ Entry ι ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
    (Γ ⊢ a ∷ Sigma A B) × Conversion (_⊢_≡ⱼ_ Γ) (B [ idₛ ◀ Fst a ]ₑ) T)
sndTmInversion t with P.sndTmInversion (tmFund t)
... | inj₁ (D , A , p , h) = inj₁ (D , tyErase A , tmErase p , eraseConversion h)
... | inj₂ (D , C , A , B , p , h) = inj₂ (D , C , tyErase A , tyErase B , tmErase p , eraseConversion h)

-- Recover the premises at the original type even after a chain
-- of conversion and cumulativity steps.
idTmInversion : Γ ⊢ Id A a b ∷ T → (Γ ⊢ A) × (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ A)
idTmInversion t = let Γ⊢A , Γ⊢a , Γ⊢b = P.idTmInversion (tmFund t)
  in tyErase Γ⊢A , tmErase Γ⊢a , tmErase Γ⊢b

reflTmInversion : Γ ⊢ Refl ∷ T →
  Σ[ A ∈ Obj ] Σ[ a ∈ Obj ] (Γ ⊢ a ∷ A) × Conversion (_⊢_≡ⱼ_ Γ) (Id A a a) T
reflTmInversion t = let A , a , Γ⊢a , steps = P.reflTmInversion (tmFund t)
  in A , a , tmErase Γ⊢a , eraseConversion steps

jTmInversion : ∀ {P d p} → Γ ⊢ J A a b P d p ∷ T →
  Σ[ i ∈ Universe ] Σ[ j ∈ Universe ]
    (Γ ⊢ A ∈ᵤ i) × (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ A) × (Γ ⊢ P ∷ Motive A a j) ×
    (Γ ⊢ d ∷ P ∙[ object ] a ∙[ object ] Refl) × (Γ ⊢ p ∷ Id A a b) × Conversion (_⊢_≡ⱼ_ Γ) (P ∙[ object ] b ∙[ object ] p) T
jTmInversion t = let
    i , j , A , a , b , P , d , p , steps = P.jTmInversion (tmFund t)
  in i , j , tmErase A , tmErase a , tmErase b , tmErase P , tmErase d , tmErase p , eraseConversion steps

liftTmInversion : ∀ {X} → Γ ⊢ LiftT X ∷ T → Γ ⊢ X
liftTmInversion t = tyErase (P.liftTmInversion (tmFund t))

quoteTmInversion : ∀ {t} → Γ ⊢ Quote t ∷ T →
  Σ[ X ∈ Obj ] (Γ ⊢ t ∷ X) × Conversion (_⊢_≡ⱼ_ Γ) (LiftT X) T
quoteTmInversion p = let X , x , h = P.quoteTmInversion (tmFund p)
  in X , tmErase x , eraseConversion h

spliceTmInversion : Γ ⊢ Splice a ∷ T →
  Σ[ X ∈ Obj ] (Γ ⊢ X) × (Γ ⊢ a ∷ LiftT X) × Conversion (_⊢_≡ⱼ_ Γ) X T
spliceTmInversion p = let X , x , a , h = P.spliceTmInversion (tmFund p)
  in X , tyErase x , tmErase a , eraseConversion h

uTmInversion : ∀ {X} → Γ ⊢ U X ∷ T → Γ ⊢ X
uTmInversion t = tyErase (P.uTmInversion (tmFund t))

freeTmInversion : ∀ {n} → Γ ⊢ Free n A ∷ T → Γ ⊢ A
freeTmInversion t = tyErase (P.freeTmInversion (tmFund t))

thunkTmInversion : ∀ {t} → Γ ⊢ Thunk t ∷ T →
  Σ[ X ∈ Comp ] (Γ ⊢ t ∷ X) × Conversion (_⊢_≡ⱼ_ Γ) (U X) T
thunkTmInversion p = let X , x , h = P.thunkTmInversion (tmFund p)
  in X , tmErase x , eraseConversion h

forceTmInversion : Γ ⊢ Force a ∷ T →
  Σ[ X ∈ Comp ] (Γ ⊢ X) × (Γ ⊢ a ∷ U X) × Conversion (_⊢_≡ⱼ_ Γ) X T
forceTmInversion p = let X , x , a , h = P.forceTmInversion (tmFund p)
  in X , tyErase x , tmErase a , eraseConversion h

retTmInversion : ∀ {n} → Γ ⊢ Ret n a ∷ T →
  Σ[ A ∈ Val ] (Γ ⊢ a ∷ A) × Conversion (_⊢_≡ⱼ_ Γ) (Free n A) T
retTmInversion p = let A , a , h = P.retTmInversion (tmFund p)
  in A , tmErase a , eraseConversion h

bindTmInversion : ∀ {n X t k} → Γ ⊢ Bind n A X t k ∷ T →
  (Γ ⊢ A) × (Γ ⊢ X) × (Γ ⊢ t ∷ Free n A) ×
    (Γ ⊢ k ∷ Cont A X) × Conversion (_⊢_≡ⱼ_ Γ) X T
bindTmInversion p = let A , X , t , k , h = P.bindTmInversion (tmFund p)
  in tyErase A , tyErase X , tmErase t , tmErase k , eraseConversion h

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
