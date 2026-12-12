{-# OPTIONS --without-K --safe #-}
module Otus.CBPV.Syntax.Typed.Properties.Inversion.Term where

open import Otus.Utils
open import Otus.CBPV.Syntax.Untyped
open import Otus.CBPV.Syntax.Typed.Base
open import Otus.CBPV.Syntax.Typed.Presupposition.Fund
open import Otus.CBPV.Syntax.Typed.Presupposition.Erase
import Otus.CBPV.Syntax.Typed.Presupposition.Inversion.Term as P
import Otus.CBPV.Syntax.Typed.Presupposition.Base as P

open import Otus.CBPV.Syntax.Typed.Cumulativity

open PropositionalEq
open Sum
open Product

record VarExistence ( Γ : Context ) ( x : ℕ ) : Set where
  constructor varExist
  field
    Γ' : Context
    A : Val
    Γ'⊢A : Γ' ⊢ A
    Γ⊢dropSX⇒Γ' : Γ ⊢ drop (suc x) ⇒ Γ'
    Γ⊢dropX⇒Γ'◁A : Γ ⊢ drop x ⇒ Γ' ◁ A

private
  variable
    x : ℕ
    u u₁ : Universe
    Γ : Context
    A B T : Tm _
    a b c : Tm _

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

tuple₁TmInversion : Γ ⊢ Tuple₁ a ∷ T → Σ[ A ∈ Val ] (Γ ⊢ a ∷ A) × Conversion (_⊢_≡ⱼ_ Γ) (Sig₁ A) T
tuple₁TmInversion t = let A , x , steps = P.tuple₁TmInversion (tmFund t)
  in A , tmErase x , eraseConversion steps

pairTmInversion : Γ ⊢ Pair a b ∷ T →
  Σ[ A ∈ Val ] Σ[ B ∈ Val ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
  (Γ ⊢ a ∷ A) × (Γ ⊢ b ∷ B [ idₛ ◀ a ]ₑ) × Conversion (_⊢_≡ⱼ_ Γ) (Sigma A B) T
pairTmInversion t = let D , C , A , B , x , y , steps = P.pairTmInversion (tmFund t)
  in D , C , tyErase A , tyErase B , tmErase x , tmErase y , eraseConversion steps

fstTmInversion : Γ ⊢ Fst a ∷ T →
  (Σ[ A ∈ Val ] (Γ ⊢ A) × (Γ ⊢ a ∷ Sig₁ A) × Conversion (_⊢_≡ⱼ_ Γ) A T) ⊎
  (Σ[ A ∈ Val ] Σ[ B ∈ Val ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
    (Γ ⊢ a ∷ Sigma A B) × Conversion (_⊢_≡ⱼ_ Γ) A T)
fstTmInversion t with P.fstTmInversion (tmFund t)
... | inj₁ (D , A , p , h) = inj₁ (D , tyErase A , tmErase p , eraseConversion h)
... | inj₂ (D , C , A , B , p , h) = inj₂ (D , C , tyErase A , tyErase B , tmErase p , eraseConversion h)

sndTmInversion : Γ ⊢ Snd a ∷ T →
  (Σ[ A ∈ Val ] (Γ ⊢ A) × (Γ ⊢ a ∷ Sig₁ A) × Conversion (_⊢_≡ⱼ_ Γ) Sig₀ T) ⊎
  (Σ[ A ∈ Val ] Σ[ B ∈ Val ] (Γ ⊢ A) × (Γ ◁ A ⊢ B) ×
    (Γ ⊢ a ∷ Sigma A B) × Conversion (_⊢_≡ⱼ_ Γ) (B [ idₛ ◀ Fst a ]ₑ) T)
sndTmInversion t with P.sndTmInversion (tmFund t)
... | inj₁ (D , A , p , h) = inj₁ (D , tyErase A , tmErase p , eraseConversion h)
... | inj₂ (D , C , A , B , p , h) = inj₂ (D , C , tyErase A , tyErase B , tmErase p , eraseConversion h)

-- Recover the premises at the original type even after a chain
-- of conversion and cumulativity steps.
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
