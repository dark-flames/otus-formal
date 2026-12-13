{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Presupposition.Inversion.Term where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Base
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Utils
open import Otus.TwoLevel.Syntax.Typed.Presupposition.WfCtx
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Relation
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Reason
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Inversion.Base
open import Otus.TwoLevel.Syntax.Typed.Presupposition.Inversion.Context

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

piTmInversion : Γ ⊢ Pi π A B ∷ T
  → Γ ⊢ A × Γ ◁ A ⊢ B
piTmInversion tm with tm
...| TmPi Γ⊢A∈u₁ Γ◁A⊢B∈u₂ = tyRussel Γ⊢A∈u₁ , tyRussel Γ◁A⊢B∈u₂
...| TmCum {u = u} Γ⊢PiAB∈u = piTmInversion Γ⊢PiAB∈u
...| TmTyConv Γ⊢PiAB∷T _ =  piTmInversion Γ⊢PiAB∷T

-- Inversion returns the declared type together with the steps used to type
-- the variable at T. In particular, raising a universe is directional.
varTmInversion : Γ ⊢ Var {ι} x ∷ T
  → Σ[ inv ∈ VarExistence Γ x ι ]
    Conversion (_⊢_≡ⱼ_ Γ) (VarExistence.A inv [ drop (suc x) ]ₑ) T
varTmInversion tm with tm
...| TmVarᶻ Γ⊢A = varExist _ _ Γ⊢A (display Γ⊢A) (SbId (ctxExt Γ⊢A)) , same
...| TmVarˢ Γ⊢VarX∷T Γ⊢B = let
    varExist Δ A Δ⊢A Γ⊢dropSX⇒Δ Γ⊢dropX⇒Δ◁A , A[dropSX]⇒T = varTmInversion Γ⊢VarX∷T
    Γ◁B⊢drop1⇒Γ = display Γ⊢B
    Γ◁B⊢drops⇒Δ = SbComp Γ⊢dropSX⇒Δ Γ◁B⊢drop1⇒Γ
    flatten = tyEqSubstSubst Δ⊢A Γ⊢dropSX⇒Δ Γ◁B⊢drop1⇒Γ
    compose = tyEqSubst₂ Δ⊢A Γ◁B⊢drops⇒Δ (SbEqDropComp Γ⊢dropSX⇒Δ Γ◁B⊢drop1⇒Γ)
    weakened = mapConversion (λ X → X [ drop 1 ]ₑ) (λ eq → equal (tyEqSubst₁ eq Γ◁B⊢drop1⇒Γ))
      (λ u → equal (tyEqUSubst Γ◁B⊢drop1⇒Γ) then raise then equal (tyEqSym (tyEqUSubst Γ◁B⊢drop1⇒Γ))) A[dropSX]⇒T
  in varExist Δ A Δ⊢A (SbDropˢ Γ⊢dropSX⇒Δ Γ⊢B) (SbDropˢ Γ⊢dropX⇒Δ◁A Γ⊢B) ,
     equal (tyEqSym (tyEqTrans flatten compose)) then weakened
...| TmCum Γ⊢VarX∈u = let inv , steps = varTmInversion Γ⊢VarX∈u in inv , steps then raise
...| TmTyConv Γ⊢VarX∷G Γ⊢G≡T = let inv , steps = varTmInversion Γ⊢VarX∷G in inv , steps then equal Γ⊢G≡T

sig₀TmInversion : Γ ⊢ Sig₀ ∷ T → Conversion (_⊢_≡ⱼ_ Γ) (Univ univ₀) T
sig₀TmInversion (TmSig₀ _) = same
sig₀TmInversion (TmCum t) = let steps = sig₀TmInversion t
  in steps then raise
sig₀TmInversion (TmTyConv t eq) = let steps = sig₀TmInversion t
  in steps then equal eq

tuple₀TmInversion : Γ ⊢ Tuple₀ ∷ T → Conversion (_⊢_≡ⱼ_ Γ) Sig₀ T
tuple₀TmInversion (TmTuple₀ _) = same
tuple₀TmInversion (TmCum t) = let steps = tuple₀TmInversion t
  in steps then raise
tuple₀TmInversion (TmTyConv t eq) = let steps = tuple₀TmInversion t
  in steps then equal eq

sig₁TmInversion : Γ ⊢ Sig₁ A ∷ T → Γ ⊢ A
sig₁TmInversion (TmSig₁ A) = tyRussel A
sig₁TmInversion (TmCum t) = sig₁TmInversion t
sig₁TmInversion (TmTyConv t _) = sig₁TmInversion t

sigmaTmInversion : Γ ⊢ Sigma A B ∷ T → Γ ⊢ A × Γ ◁ A ⊢ B
sigmaTmInversion (TmSigma A B) = tyRussel A , tyRussel B
sigmaTmInversion (TmCum t) = sigmaTmInversion t
sigmaTmInversion (TmTyConv t _) = sigmaTmInversion t

tuple₁TmInversion : Γ ⊢ Tuple₁ a ∷ T → Σ[ A ∈ Entry ι ] (Γ ⊢ a ∷ A) × Conversion (_⊢_≡ⱼ_ Γ) (Sig₁ A) T
tuple₁TmInversion (TmTuple₁ a) = _ , a , same
tuple₁TmInversion (TmCum t) = let A , x , steps = tuple₁TmInversion t
  in A , x , steps then raise
tuple₁TmInversion (TmTyConv t eq) = let A , x , steps = tuple₁TmInversion t
  in A , x , steps then equal eq

pairTmInversion : Γ ⊢ Pair a b ∷ T →
  Σ[ A ∈ Entry ι ] Σ[ B ∈ Entry ι ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
  (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ B [ idₛ ◀ a ]ₑ) × Conversion (_⊢_≡ⱼ_ Γ) (Sigma A B) T
pairTmInversion (TmPair A B a b) = _ , _ , A , B , a , b , same
pairTmInversion (TmCum t) = let D , C , A , B , x , y , steps = pairTmInversion t
  in D , C , A , B , x , y , steps then raise
pairTmInversion (TmTyConv t eq) = let D , C , A , B , x , y , steps = pairTmInversion t
  in D , C , A , B , x , y , steps then equal eq

fstTmInversion : Γ ⊢ Fst a ∷ T →
  (Σ[ A ∈ Entry ι ] (Γ ⊢ A) × (Γ ⊢ a ∷ Sig₁ A) × Conversion (_⊢_≡ⱼ_ Γ) A T) ⊎
  (Σ[ A ∈ Entry ι ] Σ[ B ∈ Entry ι ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
    (Γ ⊢ a ∷ Sigma A B) × Conversion (_⊢_≡ⱼ_ Γ) A T)
fstTmInversion (TmFst₁ A p) = inj₁ (_ , A , p , same)
fstTmInversion (TmFst A B p) = inj₂ (_ , _ , A , B , p , same)
fstTmInversion (TmCum t) with fstTmInversion t
... | inj₁ (D , A , p , h) = inj₁ (D , A , p , h then raise)
... | inj₂ (D , C , A , B , p , h) = inj₂ (D , C , A , B , p , h then raise)
fstTmInversion (TmTyConv t eq) with fstTmInversion t
... | inj₁ (D , A , p , h) = inj₁ (D , A , p , h then equal eq)
... | inj₂ (D , C , A , B , p , h) = inj₂ (D , C , A , B , p , h then equal eq)

sndTmInversion : Γ ⊢ Snd a ∷ T →
  (Σ[ A ∈ Entry ι ] (Γ ⊢ A) × (Γ ⊢ a ∷ Sig₁ A) × Conversion (_⊢_≡ⱼ_ Γ) Sig₀ T) ⊎
  (Σ[ A ∈ Entry ι ] Σ[ B ∈ Entry ι ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
    (Γ ⊢ a ∷ Sigma A B) × Conversion (_⊢_≡ⱼ_ Γ) (B [ idₛ ◀ Fst a ]ₑ) T)
sndTmInversion (TmSnd₁ A p) = inj₁ (_ , A , p , same)
sndTmInversion (TmSnd A B p) = inj₂ (_ , _ , A , B , p , same)
sndTmInversion (TmCum t) with sndTmInversion t
... | inj₁ (D , A , p , h) = inj₁ (D , A , p , h then raise)
... | inj₂ (D , C , A , B , p , h) = inj₂ (D , C , A , B , p , h then raise)
sndTmInversion (TmTyConv t eq) with sndTmInversion t
... | inj₁ (D , A , p , h) = inj₁ (D , A , p , h then equal eq)
... | inj₂ (D , C , A , B , p , h) = inj₂ (D , C , A , B , p , h then equal eq)

-- Recover the premises at the original type even after a chain
-- of conversion and cumulativity steps.
idTmInversion : Γ ⊢ Id A a b ∷ T → (Γ ⊢ A) × (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ A)
idTmInversion (TmId Γ⊢A Γ⊢a Γ⊢b) = tyRussel Γ⊢A , Γ⊢a , Γ⊢b
idTmInversion (TmCum t) = idTmInversion t
idTmInversion (TmTyConv t _) = idTmInversion t

reflTmInversion : Γ ⊢ Refl ∷ T →
  Σ[ A ∈ Obj ] Σ[ a ∈ Obj ] (Γ ⊢ a ∷ A) × Conversion (_⊢_≡ⱼ_ Γ) (Id A a a) T
reflTmInversion (TmRefl Γ⊢a) = _ , _ , Γ⊢a , same
reflTmInversion (TmCum t) = let A , a , Γ⊢a , steps = reflTmInversion t
  in A , a , Γ⊢a , steps then raise
reflTmInversion (TmTyConv t eq) = let A , a , Γ⊢a , steps = reflTmInversion t
  in A , a , Γ⊢a , steps then equal eq

jTmInversion : ∀ {P d p} → Γ ⊢ J A a b P d p ∷ T →
  Σ[ i ∈ Universe ] Σ[ j ∈ Universe ]
    (Γ ⊢ A ∈ᵤ i) × (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ A) × (Γ ⊢ P ∷ Motive A a j) ×
    (Γ ⊢ d ∷ P ∙[ object ] a ∙[ object ] Refl) × (Γ ⊢ p ∷ Id A a b) × Conversion (_⊢_≡ⱼ_ Γ) (P ∙[ object ] b ∙[ object ] p) T
jTmInversion (TmJ A a b P d p) = _ , _ , A , a , b , P , d , p , same
jTmInversion (TmCum t) = let i , j , A , a , b , P , d , p , steps = jTmInversion t
  in i , j , A , a , b , P , d , p , steps then raise
jTmInversion (TmTyConv t eq) = let i , j , A , a , b , P , d , p , steps = jTmInversion t
  in i , j , A , a , b , P , d , p , steps then equal eq

liftTmInversion : ∀ {X} → Γ ⊢ LiftT X ∷ T → Γ ⊢ X
liftTmInversion (TmLiftT x) = tyJdg _ x
liftTmInversion (TmCum t) = liftTmInversion t
liftTmInversion (TmTyConv t _) = liftTmInversion t

quoteTmInversion : ∀ {t} → Γ ⊢ Quote t ∷ T →
  Σ[ X ∈ Obj ] (Γ ⊢ t ∷ X) × Conversion (_⊢_≡ⱼ_ Γ) (LiftT X) T
quoteTmInversion (TmQuote t) = _ , t , same
quoteTmInversion (TmCum p) = let X , t , h = quoteTmInversion p in X , t , h then raise
quoteTmInversion (TmTyConv p e) = let X , t , h = quoteTmInversion p in X , t , h then equal e

spliceTmInversion : Γ ⊢ Splice a ∷ T →
  Σ[ X ∈ Obj ] (Γ ⊢ X) × (Γ ⊢ a ∷ LiftT X) × Conversion (_⊢_≡ⱼ_ Γ) X T
spliceTmInversion (TmSplice X a) = _ , X , a , same
spliceTmInversion (TmCum p) = let X , x , a , h = spliceTmInversion p in X , x , a , h then raise
spliceTmInversion (TmTyConv p e) = let X , x , a , h = spliceTmInversion p in X , x , a , h then equal e

uTmInversion : ∀ {X} → Γ ⊢ U X ∷ T → Γ ⊢ X
uTmInversion (TmU x) = tyJdg _ x
uTmInversion (TmCum t) = uTmInversion t
uTmInversion (TmTyConv t _) = uTmInversion t

freeTmInversion : ∀ {n} → Γ ⊢ Free n A ∷ T → Γ ⊢ A
freeTmInversion (TmFree a) = tyJdg _ a
freeTmInversion (TmCum t) = freeTmInversion t
freeTmInversion (TmTyConv t _) = freeTmInversion t

thunkTmInversion : ∀ {t} → Γ ⊢ Thunk t ∷ T →
  Σ[ X ∈ Comp ] (Γ ⊢ t ∷ X) × Conversion (_⊢_≡ⱼ_ Γ) (U X) T
thunkTmInversion (TmThunk t) = _ , t , same
thunkTmInversion (TmCum p) = let X , t , h = thunkTmInversion p in X , t , h then raise
thunkTmInversion (TmTyConv p e) = let X , t , h = thunkTmInversion p in X , t , h then equal e

forceTmInversion : Γ ⊢ Force a ∷ T →
  Σ[ X ∈ Comp ] (Γ ⊢ X) × (Γ ⊢ a ∷ U X) × Conversion (_⊢_≡ⱼ_ Γ) X T
forceTmInversion (TmForce X a) = _ , X , a , same
forceTmInversion (TmCum p) = let X , x , a , h = forceTmInversion p in X , x , a , h then raise
forceTmInversion (TmTyConv p e) = let X , x , a , h = forceTmInversion p in X , x , a , h then equal e

retTmInversion : ∀ {n} → Γ ⊢ Ret n a ∷ T →
  Σ[ A ∈ Val ] (Γ ⊢ a ∷ A) × Conversion (_⊢_≡ⱼ_ Γ) (Free n A) T
retTmInversion (TmRet a) = _ , a , same
retTmInversion (TmCum p) = let A , a , h = retTmInversion p in A , a , h then raise
retTmInversion (TmTyConv p e) = let A , a , h = retTmInversion p in A , a , h then equal e

bindTmInversion : ∀ {n X t k} → Γ ⊢ Bind n A X t k ∷ T →
  (Γ ⊢ A) × (Γ ⊢ X) × (Γ ⊢ t ∷ Free n A) ×
    (Γ ⊢ k ∷ Cont A X) × Conversion (_⊢_≡ⱼ_ Γ) X T
bindTmInversion (TmBind A X t k) = A , X , t , k , same
bindTmInversion (TmCum p) = let A , X , t , k , h = bindTmInversion p
  in A , X , t , k , h then raise
bindTmInversion (TmTyConv p e) = let A , X , t , k , h = bindTmInversion p
  in A , X , t , k , h then equal e

succTmInversion : Γ ⊢ Succ a ∷ T → Γ ⊢ a ∷ Nat × Conversion (_⊢_≡ⱼ_ Γ) Nat T
succTmInversion tm with tm
...| TmSucc Γ⊢a∷Nat = Γ⊢a∷Nat , same
...| TmCum Γ⊢Sa∈u = let Γ⊢a∷Nat , Nat⇒U = succTmInversion Γ⊢Sa∈u in Γ⊢a∷Nat , Nat⇒U then raise
...| TmTyConv Γ⊢Sa∷G Γ⊢G≡T = let
    Γ⊢a∷Nat , Nat⇒G = succTmInversion Γ⊢Sa∷G
  in Γ⊢a∷Nat , Nat⇒G then equal Γ⊢G≡T

natElimTmInversion : Γ ⊢ NatElim A a b c ∷ T
    → (Γ ◁ Nat ⊢ A) ×
      (Γ ⊢ a ∷ A [ idₛ ◀ Zero ]ₑ) ×
      (Γ ◁ Nat ◁ A ⊢ b ∷ A [ drop 2 ◀ Succ (Var 1) ]ₑ) ×
      (Γ ⊢ c ∷ Nat) × Conversion (_⊢_≡ⱼ_ Γ) (A [ idₛ ◀ c ]ₑ) T
natElimTmInversion tm with tm
...| TmNatElim Γ◁ℕ⊢A Γ⊢z Γ◁ℕ◁A⊢step Γ⊢c∷Nat = Γ◁ℕ⊢A , Γ⊢z , Γ◁ℕ◁A⊢step , Γ⊢c∷Nat , same
...| TmCum Γ⊢elim∈u = let
    Γ◁ℕ⊢A , Γ⊢z , Γ◁ℕ◁A⊢step , Γ⊢c∷Nat , Ac⇒U = natElimTmInversion Γ⊢elim∈u
  in Γ◁ℕ⊢A , Γ⊢z , Γ◁ℕ◁A⊢step , Γ⊢c∷Nat , Ac⇒U then raise
...| TmTyConv Γ⊢elim∷G Γ⊢G≡T = let
    Γ◁ℕ⊢A , Γ⊢z , Γ◁ℕ◁A⊢step , Γ⊢c∷Nat , Ac⇒G = natElimTmInversion Γ⊢elim∷G
  in Γ◁ℕ⊢A , Γ⊢z , Γ◁ℕ◁A⊢step , Γ⊢c∷Nat , Ac⇒G then equal Γ⊢G≡T
