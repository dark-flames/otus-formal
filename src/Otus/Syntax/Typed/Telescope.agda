{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Typed.Telescope where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Syntax.Typed.Base
open import Otus.Syntax.Typed.Properties

open Product

private
  variable
    ι : Stage
    Γ Δ Ξ : Context
    Θ Ω : Tele ι
    A B a b : Entry ι
    xs ys : Rec ι
    γ δ σ τ : Substitution
    u v : Universe

infix 6 _⊢ₜ_∈ᵤ_ _⊢ᵣ_∷_

data _⊢ₜ_∈ᵤ_ {ι : Stage} (Γ : Context) : Tele ι → Universe → Set where
  TeleEmpty : ⊢ Γ → Γ ⊢ₜ εₜ ∈ᵤ u
  TeleCons : Γ ⊢ A ∈ᵤ u → Γ ◁ A ⊢ₜ Θ ∈ᵤ u → Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u

teleCum : Γ ⊢ₜ Θ ∈ᵤ u → u ⊆ v → Γ ⊢ₜ Θ ∈ᵤ v
teleCum (TeleEmpty wf) _ = TeleEmpty wf
teleCum (TeleCons A t) le = TeleCons (liftTy A le) (teleCum t le)

teleCtx : Γ ⊢ₜ Θ ∈ᵤ u → ⊢ Γ
teleCtx (TeleEmpty wf) = wf
teleCtx (TeleCons A _) = tmWfCtx A

ctxTele : Γ ⊢ₜ Θ ∈ᵤ u → ⊢ Γ ◁ₜ Θ
ctxTele (TeleEmpty wf) = wf
ctxTele (TeleCons _ t) = ctxTele t

teleStability : ⊢ Γ ≡ⱼ Δ → Γ ⊢ₜ Θ ∈ᵤ u → Δ ⊢ₜ Θ ∈ᵤ u
teleStability eq (TeleEmpty _) = TeleEmpty (proj₂ (ctxEqWf eq))
teleStability eq (TeleCons A t) = let A′ = tmStability eq A
  in TeleCons A′ (teleStability (ctxEqExtRefl eq (tyRussel A) (tyRussel A′)) t)

teleSubst : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Γ ⊢ₜ Θ [ γ ]ₜ ∈ᵤ u
teleSubst (TeleEmpty _) g = TeleEmpty (sbWfCtx g)
teleSubst (TeleCons A t) g =
  TeleCons (TmTyConv (TmSubst A g) (tyEqUSubst g)) (teleSubst t (liftSb g (tyRussel A)))

liftTele : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Γ ◁ₜ (Θ [ γ ]ₜ) ⊢ liftₜ Θ γ ⇒ Δ ◁ₜ Θ
liftTele (TeleEmpty _) g = g
liftTele (TeleCons A t) g = liftTele t (liftSb g (tyRussel A))

TmSig : Γ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ Sig Θ ∈ᵤ u
TmSig {u = univ i} (TeleEmpty wf) = tyUnivConv (liftTyUniv i (TmSig₀ wf)) (PropositionalEq.cong univ (+-identityʳ i))
TmSig (TeleCons A (TeleEmpty _)) = TmSig₁ A
TmSig {u = u} (TeleCons A t@(TeleCons _ _)) = tyUnivConv (TmSigma A (TmSig t)) (⊔ᵤ-idem u)

tySig : Γ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ Sig Θ
tySig t = tyRussel (TmSig t)

-- Invert Sig after any number of conversions and universe lifts.
sigInversion : ∀ (Θ : Tele ι) → Γ ⊢ Sig Θ → Σ[ i ∈ Universe ] Γ ⊢ₜ Θ ∈ᵤ i
sigInversion εₜ S = univ₀ , TeleEmpty (tyWfCtx S)
sigInversion (A ▷ εₜ) S = let tyJdg u a = sig₁TyInversion S
  in u , TeleCons a (TeleEmpty (ctxExt (tyRussel a)))
sigInversion (A ▷ B ▷ Θ) S = let
    tyJdg u a , tail = sigmaTyInversion S
    v , t = sigInversion (B ▷ Θ) tail
  in u ⊔ᵤ v , TeleCons (liftTy a u₁⊆u₁⊔u₂) (teleCum t u₂⊆u₁⊔u₂)

TmEqSigSubst : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Γ ⊢ Sig Θ [ γ ]ₑ ≡ⱼ Sig (Θ [ γ ]ₜ) ∈ᵤ u
TmEqSigSubst {u = univ i} (TeleEmpty _) g =
  tyEqUnivConv (liftTyEqUniv i (TmEqSig₀Subst g)) (PropositionalEq.cong univ (+-identityʳ i))
TmEqSigSubst (TeleCons A (TeleEmpty _)) g = TmEqSig₁Subst A g
TmEqSigSubst {u = u} (TeleCons A t@(TeleCons _ _)) g = let
    D = tyRussel A
    d = TmTyConv (TmSubst A g) (tyEqUSubst g)
    c = TmEqSigSubst t (liftSb g D)
    push = TmEqSigmaSubst A (TmSig t) g
    step = TmEqSigma (tyRussel d) (tmEqRefl d) c
  in tyEqUnivConv (TmEqTrans push step) (⊔ᵤ-idem u)

sigSubst : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Γ ⊢ Sig Θ [ γ ]ₑ ≡ⱼ Sig (Θ [ γ ]ₜ)
sigSubst t g = tyEqRussel (TmEqSigSubst t g)

-- A record over γ is a sequence of terms in the same context. Its
-- k-th field is checked after extending γ by the preceding fields.
data Fields {ι : Stage} (Γ : Context) : Substitution → Tele ι → Rec ι → Set where
  nil : ⊢ Γ → Fields Γ γ εₜ εᵣ
  cons : Γ ⊢ a ∷ A [ γ ]ₑ → Fields Γ (γ ◀ a) Θ xs → Fields Γ γ (A ▷ Θ) (a ▹ xs)

data _⊢ᵣ_∷_ {ι : Stage} (Γ : Context) (xs : Rec ι) (Θ : Tele ι) : Set where
  recAt : Γ ⊢ₜ Θ ∈ᵤ u → Fields Γ idₛ Θ xs → Γ ⊢ᵣ xs ∷ Θ

fieldsStability : ⊢ Γ ≡ⱼ Δ → Fields Γ γ Θ xs → Fields Δ γ Θ xs
fieldsStability eq (nil _) = nil (proj₂ (ctxEqWf eq))
fieldsStability eq (cons a xs) = cons (tmStability eq a) (fieldsStability eq xs)

recStability : ⊢ Γ ≡ⱼ Δ → Γ ⊢ᵣ xs ∷ Θ → Δ ⊢ᵣ xs ∷ Θ
recStability eq (recAt t xs) = recAt (teleStability eq t) (fieldsStability eq xs)

extendFields : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ Θ xs → Γ ⊢ γ ◀ᵣ xs ⇒ Δ ◁ₜ Θ
extendFields (TeleEmpty _) g (nil _) = g
extendFields (TeleCons A t) g (cons a xs) = extendFields t (SbExt g (tyRussel A) a) xs

-- Pushing a substitution through all fields commutes with appending
-- them to the base substitution.
extendComp : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ Θ xs → Ξ ⊢ δ ⇒ Γ →
  Ξ ⊢ (γ ◀ᵣ xs) ∘ δ ≡ⱼ (γ ∘ δ) ◀ᵣ (xs [ δ ]ᵣ) ⇒ Δ ◁ₜ Θ
fieldsSubst : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ Θ xs → Ξ ⊢ δ ⇒ Γ →
  Fields Ξ (γ ∘ δ) Θ (xs [ δ ]ᵣ)

fieldsConv : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ≡ⱼ σ ⇒ Δ → Fields Γ γ Θ xs → Fields Γ σ Θ xs
fieldsConv (TeleEmpty _) _ (nil wf) = nil wf
fieldsConv (TeleCons A t) eq (cons a xs) = let
    a′ = TmTyConv a (tyEqSubst₂ (tyRussel A) (proj₁ (sbEqWf eq)) eq)
  in cons a′ (fieldsConv t (sbEqExt₁ eq (tyRussel A) a) xs)

extendCong : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ≡ⱼ σ ⇒ Δ → Fields Γ γ Θ xs →
  Γ ⊢ γ ◀ᵣ xs ≡ⱼ σ ◀ᵣ xs ⇒ Δ ◁ₜ Θ
extendCong (TeleEmpty _) eq (nil _) = eq
extendCong (TeleCons A t) eq (cons a xs) = extendCong t (sbEqExt₁ eq (tyRussel A) a) xs

fieldsSubst (TeleEmpty _) _ (nil _) d = nil (sbWfCtx d)
fieldsSubst (TeleCons A t) g (cons a xs) d = let
    D = tyRussel A
    ga = SbExt g D a
    a′ = TmTyConv (TmSubst a d) (tyEqSubstSubst D g d)
  in cons a′ (fieldsConv t (SbEqExtComp ga d) (fieldsSubst t ga xs d))

extendComp (TeleEmpty _) g (nil _) d = sbEqRefl (SbComp g d)
extendComp (TeleCons A t) g (cons a xs) d = let
    ga = SbExt g (tyRussel A) a
    step = extendCong t (SbEqExtComp ga d) (fieldsSubst t ga xs d)
  in SbEqTrans (extendComp t ga xs d) step

-- Moving the substitution between the telescope and the fields.
-- liftPair is the commuting square under the next dependent binder.
fieldsOut : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Ξ ⊢ δ ⇒ Γ →
  Fields Ξ δ (Θ [ γ ]ₜ) xs → Fields Ξ (γ ∘ δ) Θ xs
fieldsOut (TeleEmpty _) _ _ (nil wf) = nil wf
fieldsOut (TeleCons A t) g d (cons a xs) = let
    D = tyRussel A
    ext = SbExt d (tySubst D g) a
    tail = fieldsOut t (liftSb g D) ext xs
  in cons (TmTyConv a (tyEqSubstSubst D g d)) (fieldsConv t (liftPair g D d a) tail)

fieldsIn : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Ξ ⊢ δ ⇒ Γ →
  Fields Ξ (γ ∘ δ) Θ xs → Fields Ξ δ (Θ [ γ ]ₜ) xs
fieldsIn (TeleEmpty _) _ _ (nil wf) = nil wf
fieldsIn (TeleCons A t) g d (cons a xs) = let
    D = tyRussel A
    a′ = tmTyConv' a (tyEqSubstSubst D g d)
    ext = SbExt d (tySubst D g) a′
    tail = fieldsConv t (SbEqSym (liftPair g D d a′)) xs
  in cons a′ (fieldsIn t (liftSb g D) ext tail)

asFields : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Γ ⊢ᵣ xs ∷ Θ [ γ ]ₜ → Fields Γ γ Θ xs
asFields t g (recAt _ xs) = let id = SbId (sbWfCtx g)
  in fieldsConv t (SbEqIdᵣ g id) (fieldsOut t g id xs)

asRecord : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ Θ xs → Γ ⊢ᵣ xs ∷ Θ [ γ ]ₜ
asRecord t g xs = let id = SbId (sbWfCtx g)
  in recAt (teleSubst t g) (fieldsIn t g id (fieldsConv t (SbEqSym (SbEqIdᵣ g id)) xs))

RecEmpty : ⊢ Γ → Γ ⊢ᵣ εᵣ {ι} ∷ εₜ
RecEmpty wf = recAt (TeleEmpty {u = univ₀} wf) (nil wf)

RecCons : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ a ∷ A → Γ ⊢ᵣ xs ∷ Θ [ idₛ ◀ a ]ₜ →
  Γ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ)
RecCons t@(TeleCons A tail) a xs = let D = tyRussel A
  in recAt t (cons (tmTyConv' a (tyEqSubstId D)) (asFields tail (section D a) xs))

recInversion : Γ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) → (Γ ⊢ a ∷ A) × (Γ ⊢ᵣ xs ∷ Θ [ idₛ ◀ a ]ₜ)
recInversion (recAt (TeleCons A t) (cons a xs)) = let
    D = tyRussel A
    x = TmTyConv a (tyEqSubstId D)
  in x , asRecord t (section D x) xs

recSubst : Δ ⊢ᵣ xs ∷ Θ → Γ ⊢ γ ⇒ Δ → Γ ⊢ᵣ xs [ γ ]ᵣ ∷ Θ [ γ ]ₜ
recSubst (recAt t xs) g = let id = SbId (teleCtx t)
  in asRecord t g (fieldsConv t (SbEqIdₗ id g) (fieldsSubst t id xs g))

-- Equality is pointwise in the left context, like congruence of Π.
data TeleEq {ι : Stage} (Γ : Context) : Tele ι → Tele ι → Set where
  teEmpty : ⊢ Γ → TeleEq Γ εₜ εₜ
  teCons : Γ ⊢ A ≡ⱼ B → TeleEq (Γ ◁ A) Θ Ω → TeleEq Γ (A ▷ Θ) (B ▷ Ω)

teleRefl : Γ ⊢ₜ Θ ∈ᵤ u → TeleEq Γ Θ Θ
teleRefl (TeleEmpty wf) = teEmpty wf
teleRefl (TeleCons A t) = teCons (tyEqRefl (tyRussel A)) (teleRefl t)

teleExtendEq : ⊢ Γ ≡ⱼ Δ → TeleEq Γ Θ Ω → ⊢ Γ ◁ₜ Θ ≡ⱼ Δ ◁ₜ Ω
teleExtendEq e (teEmpty _) = e
teleExtendEq e (teCons eq t) = let A , B = tyEqWf eq
  in teleExtendEq (CEqExt e A B eq) t

teleSubstEq : TeleEq Δ Θ Ω → Γ ⊢ γ ≡ⱼ δ ⇒ Δ → TeleEq Γ (Θ [ γ ]ₜ) (Ω [ δ ]ₜ)
teleSubstEq (teEmpty _) eq = teEmpty (sbEqWfCtx eq)
teleSubstEq (teCons ab t) eq = let
    A = proj₁ (tyEqWf ab)
    g = proj₁ (sbEqWf eq)
    D = tySubst A g
    wk = display D
    x = TmTyConv (TmVarᶻ D) (tyEqSubstSubst A g wk)
    l = sbEqExt₁ (sbEqComp₁ eq wk) A x
  in teCons (tyEqSubst ab g eq) (teleSubstEq t l)

private
  teleIdAt : Γ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ idₛ ≡ⱼ γ ⇒ Γ → TeleEq Γ Θ (Θ [ γ ]ₜ)
  teleIdAt (TeleEmpty wf) _ = teEmpty wf
  teleIdAt (TeleCons A t) eq = let
      D = tyRussel A
      id = SbId (tyWfCtx D)
      a = tyEqTrans (tyEqSym (tyEqSubstId D)) (tyEqSubst₂ D id eq)
      wk = display D
      tail = SbEqTrans (SbEqSym (SbEqIdₗ id wk)) (sbEqComp₁ eq wk)
      l = SbEqTrans (SbEqSym (SbEqExtVar (TmVarᶻ D))) (sbEqExt₁ tail D (TmVarᶻ D))
    in teCons a (teleIdAt t l)

  liftComposition : Ξ ⊢ A → Δ ⊢ γ ⇒ Ξ → Γ ⊢ δ ⇒ Δ →
    Γ ◁ (A [ γ ]ₑ [ δ ]ₑ) ⊢ liftAt A γ ∘ liftAt A δ ≡ⱼ liftAt A (γ ∘ δ) ⇒ Ξ ◁ A
  liftComposition A g d = let
      D = tySubst A g
      C = tySubst D d
      wk = display C
      x = TmTyConv (TmVarᶻ C) (tyEqSubstSubst D d wk)
      first = liftPair g A (SbComp d wk) x
      rest = SbEqSym (SbEqCompAssoc g d wk)
      y = TmTyConv x (tyEqSubstSubst A g (SbComp d wk))
    in SbEqTrans first (sbEqExt₁ rest A y)

  teleCompAt : Ξ ⊢ₜ Θ ∈ᵤ u → Δ ⊢ γ ⇒ Ξ → Γ ⊢ δ ⇒ Δ → Γ ⊢ γ ∘ δ ≡ⱼ σ ⇒ Ξ →
    TeleEq Γ (Θ [ γ ]ₜ [ δ ]ₜ) (Θ [ σ ]ₜ)
  teleCompAt (TeleEmpty _) _ d _ = teEmpty (sbWfCtx d)
  teleCompAt (TeleCons A t) g d eq = let
      D = tyRussel A
      C = tySubst D g
      B = tySubst C d
      a = tyEqTrans (tyEqSubstSubst D g d) (tyEqSubst₂ D (SbComp g d) eq)
      wk = display B
      x = TmTyConv (TmVarᶻ B) (tyEq3Sb D g d wk)
      l = SbEqTrans (liftComposition D g d) (sbEqExt₁ (sbEqComp₁ eq wk) D x)
    in teCons a (teleCompAt t (liftSb g D) (liftSb d C) l)

teleId : Γ ⊢ₜ Θ ∈ᵤ u → TeleEq Γ Θ (Θ [ idₛ ]ₜ)
teleId t = teleIdAt t (sbEqRefl (SbId (teleCtx t)))

teleComp : Ξ ⊢ₜ Θ ∈ᵤ u → Δ ⊢ γ ⇒ Ξ → Γ ⊢ δ ⇒ Δ →
  TeleEq Γ (Θ [ γ ]ₜ [ δ ]ₜ) (Θ [ γ ∘ δ ]ₜ)
teleComp t g d = teleCompAt t g d (sbEqRefl (SbComp g d))

sigCong : TeleEq Γ Θ Ω → Γ ⊢ Sig Θ ≡ⱼ Sig Ω
sigCong (teEmpty wf) = tyEqRefl (tySig₀ wf)
sigCong (teCons (tyEqJdg _ a) (teEmpty _)) = tyEqRussel (TmEqSig₁ a)
sigCong (teCons a t@(teCons _ _)) = tyEqSigma (proj₁ (tyEqWf a)) a (sigCong t)

data FieldsEq {ι : Stage} (Γ : Context) : Substitution → Tele ι → Rec ι → Rec ι → Set where
  feNil : ⊢ Γ → FieldsEq Γ γ εₜ εᵣ εᵣ
  feCons : Γ ⊢ a ≡ⱼ b ∷ A [ γ ]ₑ → FieldsEq Γ (γ ◀ a) Θ xs ys →
    FieldsEq Γ γ (A ▷ Θ) (a ▹ xs) (b ▹ ys)

fieldsRefl : Fields Γ γ Θ xs → FieldsEq Γ γ Θ xs xs
fieldsRefl (nil wf) = feNil wf
fieldsRefl (cons a xs) = feCons (tmEqRefl a) (fieldsRefl xs)

fieldsLeft : FieldsEq Γ γ Θ xs ys → Fields Γ γ Θ xs
fieldsLeft (feNil wf) = nil wf
fieldsLeft (feCons a xs) = cons (proj₁ (tmEqWf a)) (fieldsLeft xs)

extendEq : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ≡ⱼ σ ⇒ Δ → FieldsEq Γ γ Θ xs ys →
  Γ ⊢ γ ◀ᵣ xs ≡ⱼ σ ◀ᵣ ys ⇒ Δ ◁ₜ Θ
extendEq (TeleEmpty _) eq (feNil _) = eq
extendEq (TeleCons A t) eq (feCons a xs) = extendEq t (SbEqExt eq (tyRussel A) a) xs

fieldsEqSubst : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → FieldsEq Γ γ Θ xs ys → Ξ ⊢ δ ≡ⱼ τ ⇒ Γ →
  Ξ ⊢ γ ∘ δ ≡ⱼ σ ⇒ Δ → FieldsEq Ξ σ Θ (xs [ δ ]ᵣ) (ys [ τ ]ᵣ)
fieldsEqSubst (TeleEmpty _) _ (feNil _) e _ = feNil (sbEqWfCtx e)
fieldsEqSubst (TeleCons A t) g (feCons a xs) e q = let
    D = tyRussel A
    d = proj₁ (sbEqWf e)
    ga = SbExt g D (proj₁ (tmEqWf a))
    arg = TmEqConv (TmEqSubst a e) (tyEqSubstSubst D g d)
    step = SbEqTrans (SbEqExtComp ga d) (sbEqExt₁ q D (proj₁ (tmEqWf arg)))
  in feCons (TmEqConv arg (tyEqSubst₂ D (SbComp g d) q)) (fieldsEqSubst t ga xs e step)

fieldsId : Fields Γ γ Θ xs → FieldsEq Γ γ Θ xs (xs [ idₛ ]ᵣ)
fieldsId (nil wf) = feNil wf
fieldsId (cons a xs) = feCons (TmEqSym (TmEqSubstId a)) (fieldsId xs)

fieldsComp : ∀ {Φ} → Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ Θ xs →
  Ξ ⊢ δ ⇒ Γ → Φ ⊢ τ ⇒ Ξ → Φ ⊢ γ ∘ (δ ∘ τ) ≡ⱼ σ ⇒ Δ →
  FieldsEq Φ σ Θ (xs [ δ ∘ τ ]ᵣ) (xs [ δ ]ᵣ [ τ ]ᵣ)
fieldsComp (TeleEmpty _) _ (nil _) _ t _ = feNil (sbWfCtx t)
fieldsComp (TeleCons A T) g (cons a xs) d t q = let
    D = tyRussel A
    dt = SbComp d t
    ga = SbExt g D a
    arg = TmEqConv (TmEqSym (TmEqSubstSubst a d t)) (tyEqSubstSubst D g dt)
    step = SbEqTrans (SbEqExtComp ga dt) (sbEqExt₁ q D (proj₁ (tmEqWf arg)))
  in feCons (TmEqConv arg (tyEqSubst₂ D (SbComp g dt) q)) (fieldsComp T ga xs d t step)
