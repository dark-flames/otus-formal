{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Tuple where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Syntax.Typed.Base
open import Otus.TwoLevel.Syntax.Typed.Properties
open import Otus.TwoLevel.Syntax.Typed.Telescope

open Product
open PropositionalEq using (_≡_; refl; cong; ≡-trans)

private
  variable
    ι : Stage
    Γ Δ Ξ : Context
    Θ Ω : Tele ι
    A B a b r s : Entry ι
    xs ys : Rec ι
    γ δ : Substitution
    u : Universe
    k i j : ℕ

-- Keep the accumulated substitution outside the telescope. In each
-- binary step the second component changes from B[γ ◀ a] to
-- B[lift γ][id ◀ a]. instantiateFamily relates exactly these fibers.
tupleCong : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → FieldsEq Γ γ Θ xs ys →
  Γ ⊢ Tuple xs ≡ⱼ Tuple ys ∷ Sig Θ [ γ ]ₑ
tupleCong (TeleEmpty _) g (feNil wf) = tmEqConv' (tmEqRefl (TmTuple₀ wf)) (tyEqSig₀Subst g)
tupleCong (TeleCons A (TeleEmpty _)) g (feCons eq (feNil _)) =
  tmEqConv' (TmEqTuple₁ eq) (tyEqSig₁Subst (tyRussel A) g)
tupleCong (TeleCons A t@(TeleCons _ _)) g (feCons eq rest@(feCons _ _)) = let
    D = tyRussel A
    C = tySig t
    x = proj₁ (tmEqWf eq)
    tail = tupleCong t (SbExt g D x) rest
    arg = tmEqConv' tail (instantiateFamily g D C x)
    pair = TmEqPair (tySubst D g) (tySubst C (liftSb g D)) eq arg
  in tmEqConv' pair (tyEqSigmaSubst D C g)

tupleAt : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ Θ xs → Γ ⊢ Tuple xs ∷ Sig Θ [ γ ]ₑ
tupleAt t g xs = proj₁ (tmEqWf (tupleCong t g (fieldsRefl xs)))

TmTuple : Γ ⊢ᵣ xs ∷ Θ → Γ ⊢ Tuple xs ∷ Sig Θ
TmTuple (recAt t xs) = TmTyConv (tupleAt t (SbId (teleCtx t)) xs) (tyEqSubstId (tySig t))

TmEqTuple : Γ ⊢ₜ Θ ∈ᵤ u → FieldsEq Γ idₛ Θ xs ys → Γ ⊢ Tuple xs ≡ⱼ Tuple ys ∷ Sig Θ
TmEqTuple t eq = TmEqConv (tupleCong t (SbId (teleCtx t)) eq) (tyEqSubstId (tySig t))

TmEqTupleSubst : Δ ⊢ᵣ xs ∷ Θ → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Tuple xs [ γ ]ₑ ≡ⱼ Tuple (xs [ γ ]ᵣ) ∷ Sig Θ [ γ ]ₑ
TmEqTupleSubst (recAt (TeleEmpty _) (nil _)) g = tmEqConv' (TmEqTuple₀Subst g) (tyEqSig₀Subst g)
TmEqTupleSubst rec@(recAt (TeleCons _ (TeleEmpty _)) (cons _ (nil _))) g =
  TmEqTuple₁Subst (proj₁ (recInversion rec)) g
TmEqTupleSubst rec@(recAt (TeleCons A t@(TeleCons _ _)) (cons _ (cons _ _))) g = let
    D = tyRussel A
    C = tySig t
    a , rest = recInversion rec
    tail = sigSubst t (section D a)
    b = tmTyConv' (TmTuple rest) tail
    push = TmEqPairSubst D C a b g
    eq = tmEqConv' (TmEqTupleSubst rest g) (tyEqSubst₁ tail g)
    step = TmEqPair (tySubst D g) (tySubst C (liftSb g D))
                    (tmEqRefl (TmSubst a g)) (tmEqConv' eq (fiberSubst g D C a))
  in TmEqTrans push (tmEqConv' step (tyEqSigmaSubst D C g))

-- Both observations of an equal pair use the left representative's
-- prefix. This invariant is maintained across any number of fields.
observeAt : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Γ ⊢ r ≡ⱼ s ∷ Sig (A ▷ Θ) [ γ ]ₑ →
  (Γ ⊢ Fst r ≡ⱼ Fst s ∷ A [ γ ]ₑ) ×
  (Γ ⊢ Snd r ≡ⱼ Snd s ∷ Sig Θ [ γ ◀ Fst r ]ₑ)
observeAt (TeleCons A (TeleEmpty _)) g eq = let
    D = tyRussel A
    D′ = tySubst D g
    e = TmEqConv eq (tyEqSig₁Subst D g)
    head = TmEqFst₁ D′ e
    tail = tyEqSig₀Subst (SbExt g D (proj₁ (tmEqWf head)))
  in head , tmEqConv' (TmEqSnd₁ D′ e) tail
observeAt (TeleCons A t@(TeleCons _ _)) g eq = let
    D = tyRussel A
    C = tySig t
    D′ = tySubst D g
    C′ = tySubst C (liftSb g D)
    e = TmEqConv eq (tyEqSigmaSubst D C g)
    head = TmEqFst D′ C′ e
    tail = instantiateFamily g D C (proj₁ (tmEqWf head))
  in head , TmEqConv (TmEqSnd D′ C′ e) tail

-- A lookup path certifies the bound. Each step grows the context
-- and the substitution by one projected field.
record Focus {ι : Stage} (Γ : Context) (γ : Substitution) (r s : Entry ι) (Θ : Tele ι) (u : Universe) : Set where
  constructor focus
  field
    {base} : Context
    remaining : base ⊢ₜ Θ ∈ᵤ u
    arguments : Γ ⊢ γ ⇒ base
    slices : Γ ⊢ r ≡ⱼ s ∷ Sig Θ [ γ ]ₑ

focusAt : Γ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ r ≡ⱼ s ∷ Sig Θ → Suffix Θ k Ω →
  Focus Γ (prefix r k) (dropFields r k) (dropFields s k) Ω u
focusAt t eq suffixHere = focus t (SbId (teleCtx t)) (tmEqConv' eq (tyEqSubstId (tySig t)))
focusAt t eq (suffixStep path) with focusAt t eq path
... | focus v@(TeleCons A tail) g pair = let
    x , y = observeAt v g pair
  in focus tail (SbExt g (tyRussel A) (proj₁ (tmEqWf x))) y

TmEqProj : Γ ⊢ r ≡ⱼ s ∷ Sig Θ → Suffix Θ k (A ▷ Ω) →
  Γ ⊢ Proj r k ≡ⱼ Proj s k ∷ A [ prefix r k ]ₑ
TmEqProj {Θ = Θ} eq path = let
    _ , t = sigInversion Θ (tmEqWfTy eq)
    focus v g pair = focusAt t eq path
  in proj₁ (observeAt v g pair)

TmEqTail : Γ ⊢ r ≡ⱼ s ∷ Sig Θ → Suffix Θ k (A ▷ Ω) →
  Γ ⊢ Tail r k ≡ⱼ Tail s k ∷ Sig (Ω [ prefix r (suc k) ]ₜ)
TmEqTail {Θ = Θ} eq path with focusAt (proj₂ (sigInversion Θ (tmEqWfTy eq))) eq path
... | focus v@(TeleCons A tail) g pair = let
    x , y = observeAt v g pair
  in TmEqConv y (sigSubst tail (SbExt g (tyRussel A) (proj₁ (tmEqWf x))))

TmProj : Γ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ Ω) → Γ ⊢ Proj r k ∷ A [ prefix r k ]ₑ
TmProj r path = proj₁ (tmEqWf (TmEqProj (tmEqRefl r) path))

TmTail : Γ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ Ω) → Γ ⊢ Tail r k ∷ Sig (Ω [ prefix r (suc k) ]ₜ)
TmTail r path = proj₁ (tmEqWf (TmEqTail (tmEqRefl r) path))

-- The η expansion really is a record in the metatheory. This lemma
-- includes the empty telescope, unlike the judgmental η rule below.
projectionFields : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ prefix r k ⇒ Δ →
  Γ ⊢ dropFields r k ∷ Sig Θ [ prefix r k ]ₑ → Fields Γ (prefix r k) Θ (projections r k Θ)
projectionFields (TeleEmpty _) g _ = nil (sbWfCtx g)
projectionFields {r = r} {k} t@(TeleCons A tail) g p = let
    x , y = observeAt t g (tmEqRefl p)
    a = proj₁ (tmEqWf x)
    ext = SbExt g (tyRussel A) a
  in cons a (projectionFields {r = r} {k = suc k} tail ext (proj₁ (tmEqWf y)))

asProjections : Γ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ r ∷ Sig Θ → Γ ⊢ᵣ projections r 0 Θ ∷ Θ
asProjections {r = r} t p = recAt t (projectionFields {r = r} {k = 0} t (SbId (teleCtx t))
  (tmTyConv' p (tyEqSubstId (tySig t))))

private
  etaFrom : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ prefix r k ⇒ Δ →
    Γ ⊢ dropFields r k ∷ Sig (A ▷ Θ) [ prefix r k ]ₑ →
    Γ ⊢ dropFields r k ≡ⱼ Tuple (projections r k (A ▷ Θ)) ∷ Sig (A ▷ Θ) [ prefix r k ]ₑ
  etaFrom (TeleCons A (TeleEmpty _)) g p = let
      D = tyRussel A
      view = tyEqSig₁Subst D g
    in tmEqConv' (TmEqSig₁Eta (tySubst D g) (TmTyConv p view)) view
  etaFrom {r = r} {k} (TeleCons A t@(TeleCons _ _)) g p = let
      D = tyRussel A
      C = tySig t
      D′ = tySubst D g
      C′ = tySubst C (liftSb g D)
      view = tyEqSigmaSubst D C g
      q = TmTyConv p view
      x = TmFst D′ C′ q
      conv = instantiateFamily g D C x
      y = TmTyConv (TmSnd D′ C′ q) conv
      tail = etaFrom {r = r} {k = suc k} t (SbExt g D x) y
      step = TmEqPair D′ C′ (tmEqRefl x) (tmEqConv' tail conv)
    in tmEqConv' (TmEqTrans (TmEqSigmaEta D′ C′ q) step) view

SigEta : Γ ⊢ r ∷ Sig (A ▷ Θ) → Γ ⊢ r ≡ⱼ Tuple (projections r 0 (A ▷ Θ)) ∷ Sig (A ▷ Θ)
SigEta {r = r} {A} {Θ} p = let
    S = tmWfTy p
    _ , t = sigInversion (A ▷ Θ) S
    id = tyEqSubstId S
  in TmEqConv (etaFrom {r = r} {k = 0} t (SbId (tmWfCtx p)) (tmTyConv' p id)) id

-- A last slice computes even on a neutral. The source has one field
-- left and thus admits η. The result has none and needs no η.
TailLast : Γ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ εₜ) → Γ ⊢ Tail r k ≡ⱼ Tuple₀ ∷ Sig₀
TailLast {Θ = Θ} p path with focusAt (proj₂ (sigInversion Θ (tmWfTy p))) (tmEqRefl p) path
... | focus (TeleCons A _) g pair = let D = tyRussel A
  in lastTail (tySubst D g) (TmTyConv (proj₁ (tmEqWf pair)) (tyEqSig₁Subst D g))

private
  literal : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ (A ▷ Θ) (a ▹ xs) →
    (Γ ⊢ Fst (Tuple (a ▹ xs)) ≡ⱼ a ∷ A [ γ ]ₑ) ×
    (Γ ⊢ Snd (Tuple (a ▹ xs)) ≡ⱼ Tuple xs ∷ Sig Θ [ γ ◀ a ]ₑ)
  literal (TeleCons A (TeleEmpty _)) g (cons a (nil _)) =
    TmEqFst₁Beta a , tmEqConv' (TmEqSnd₁Beta a) (tyEqSig₀Subst (SbExt g (tyRussel A) a))
  literal (TeleCons A t@(TeleCons _ _)) g (cons a xs@(cons _ _)) = let
      D = tyRussel A
      C = tySig t
      D′ = tySubst D g
      C′ = tySubst C (liftSb g D)
      conv = instantiateFamily g D C a
      b = tmTyConv' (tupleAt t (SbExt g D a) xs) conv
    in TmEqFstBeta D′ C′ a b , TmEqConv (TmEqSndBeta D′ C′ a b) conv

module _ where
  -- When the original term is a literal, β replaces each projected
  -- prefix by its actual fields before descending into the suffix.
  betaStep : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ (A ▷ Θ) (a ▹ xs) →
    Γ ⊢ r ≡ⱼ Tuple (a ▹ xs) ∷ Sig (A ▷ Θ) [ γ ]ₑ →
    (Γ ⊢ Fst r ≡ⱼ a ∷ A [ γ ]ₑ) × (Γ ⊢ Snd r ≡ⱼ Tuple xs ∷ Sig Θ [ γ ◀ a ]ₑ)
  betaStep t@(TeleCons A tail) g xs eq = let
      x , y = observeAt t g eq
      l , m = literal t g xs
      head = TmEqTrans x l
      ext = SbExt g (tyRussel A) (proj₁ (tmEqWf head))
      step = SbEqExt (sbEqRefl g) (tyRussel A) head
      conv = tyEqSubst₂ (tySig tail) ext step
    in head , TmEqTrans (TmEqConv y conv) m

private
  record LiteralAt {ι : Stage} (Γ : Context) (γ : Substitution) (r : Entry ι) (xs : Rec ι) (Θ : Tele ι) (u : Universe) : Set where
    constructor literalAt
    field
      {base} : Context
      tele : base ⊢ₜ Θ ∈ᵤ u
      sub : Γ ⊢ γ ⇒ base
      fields : Fields Γ γ Θ xs
      value : Γ ⊢ r ≡ⱼ Tuple xs ∷ Sig Θ [ γ ]ₑ

  literalFocus : Γ ⊢ₜ Θ ∈ᵤ u → Fields Γ idₛ Θ xs → Suffix Θ k Ω → RecSuffix xs k γ ys →
    LiteralAt Γ γ (dropFields (Tuple xs) k) ys Ω u
  literalFocus t xs suffixHere rstart = let id = SbId (teleCtx t)
    in literalAt t id xs (tmEqRefl (tupleAt t id xs))
  literalFocus t xs (suffixStep path) (rnext pos) with literalFocus t xs path pos
  ... | literalAt v@(TeleCons A tail) g fs@(cons a ys) eq =
    literalAt tail (SbExt g (tyRussel A) a) ys (proj₂ (betaStep v g fs eq))

ProjBeta : Γ ⊢ᵣ xs ∷ Θ → Suffix Θ k (A ▷ Ω) → RecSuffix xs k γ (a ▹ ys) →
  Γ ⊢ Proj (Tuple xs) k ≡ⱼ a ∷ A [ γ ]ₑ
ProjBeta (recAt t xs) path pos = let literalAt v g fs eq = literalFocus t xs path pos
  in proj₁ (betaStep v g fs eq)

TailBeta : Γ ⊢ᵣ xs ∷ Θ → Suffix Θ k (A ▷ Ω) → RecSuffix xs k γ (a ▹ ys) →
  Γ ⊢ Tail (Tuple xs) k ≡ⱼ Tuple ys ∷ Sig (Ω [ γ ◀ a ]ₜ)
TailBeta (recAt t xs) path pos with literalFocus t xs path pos
... | literalAt v@(TeleCons A tail) g fs@(cons a _) eq =
  TmEqConv (proj₂ (betaStep v g fs eq)) (sigSubst tail (SbExt g (tyRussel A) a))

-- Fusion holds already on raw terms. The same equality thus works
-- at every type, including the empty result of the final projection.
dropFusion : ∀ (r : Entry ι) i j → dropFields (dropFields r i) j ≡ dropFields r (i + j)
dropFusion r i zero = cong (dropFields r) (PropositionalEq.≡-sym (+-identityʳ i))
dropFusion r i (suc j) = ≡-trans (cong Snd (dropFusion r i j))
  (cong (dropFields r) (PropositionalEq.≡-sym (+-suc i j)))

TailProj : ∀ (r : Entry ι) i j → Proj (Tail r i) j ≡ Proj r (suc i + j)
TailProj r i j = cong Fst (dropFusion r (suc i) j)

TailTail : ∀ (r : Entry ι) i j → Tail (Tail r i) j ≡ Tail r (suc i + j)
TailTail r i j = cong Snd (dropFusion r (suc i) j)

TmEqTailProj : Γ ⊢ r ∷ Sig Θ → Suffix Θ (suc i + j) (A ▷ Ω) →
  Γ ⊢ Proj (Tail r i) j ≡ⱼ Proj r (suc i + j) ∷ A [ prefix r (suc i + j) ]ₑ
TmEqTailProj {r = r} {i = i} {j} p path rewrite TailProj r i j = tmEqRefl (TmProj p path)

TmEqTailTail : Γ ⊢ r ∷ Sig Θ → Suffix Θ (suc i + j) (A ▷ Ω) →
  Γ ⊢ Tail (Tail r i) j ≡ⱼ Tail r (suc i + j) ∷ Sig (Ω [ prefix r (suc (suc i + j)) ]ₜ)
TmEqTailTail {r = r} {i = i} {j} p path rewrite TailTail r i j = tmEqRefl (TmTail p path)

module _ where
  -- Push a substitution through both observations at once. When the
  -- remaining shape is binary, FstSubst changes the type of Snd.
  observeSubst : Ξ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Δ ⊢ δ ⇒ Ξ → Δ ⊢ r ∷ Sig (A ▷ Θ) [ δ ]ₑ →
    Γ ⊢ γ ⇒ Δ → Γ ⊢ r [ γ ]ₑ ≡ⱼ s ∷ Sig (A ▷ Θ) [ δ ]ₑ [ γ ]ₑ →
    (Γ ⊢ Fst r [ γ ]ₑ ≡ⱼ Fst s ∷ A [ δ ]ₑ [ γ ]ₑ) ×
    (Γ ⊢ Snd r [ γ ]ₑ ≡ⱼ Snd s ∷ Sig Θ [ δ ◀ Fst r ]ₑ [ γ ]ₑ)
  observeSubst (TeleCons A (TeleEmpty _)) d p g eq = let
      D = tyRussel A
      D′ = tySubst D d
      view = tyEqSig₁Subst D d
      q = TmTyConv p view
      change = TmEqConv eq (tyEqSubst₁ view g)
      step = TmEqConv change (tyEqSig₁Subst D′ g)
      D″ = tySubst D′ g
      first = TmEqTrans (TmEqFst₁Subst D′ q g) (TmEqFst₁ D″ step)
      last = TmEqTrans (TmEqConv (TmEqSnd₁Subst D′ q g) (tyEqSig₀Subst g)) (TmEqSnd₁ D″ step)
      ext = SbExt d D (TmFst₁ D′ q)
      conv = tyEqTrans (tyEqSubst₁ (tyEqSig₀Subst ext) g) (tyEqSig₀Subst g)
    in first , tmEqConv' last conv
  observeSubst (TeleCons A t@(TeleCons _ _)) d p g eq = let
      D = tyRussel A
      C = tySig t
      D′ = tySubst D d
      C′ = tySubst C (liftSb d D)
      view = tyEqSigmaSubst D C d
      q = TmTyConv p view
      change = TmEqConv eq (tyEqSubst₁ view g)
      step = TmEqConv change (tyEqSigmaSubst D′ C′ g)
      D″ = tySubst D′ g
      C″ = tySubst C′ (liftSb g D′)
      f = TmFst D′ C′ q
      push = TmEqFstSubst D′ C′ q g
      first = TmEqTrans push (TmEqFst D″ C″ step)
      back = tyEqSym (fiberEq D″ C″ (TmSubst f g) push)
      conv = tyEqTrans back (fiberSubst g D′ C′ f)
      tail = TmEqTrans (TmEqSndSubst D′ C′ q g) (TmEqConv (TmEqSnd D″ C″ step) conv)
    in first , TmEqConv tail (tyEqSubst₁ (instantiateFamily d D C f) g)

private
  atSubst : Δ ⊢ₜ Θ ∈ᵤ u → Δ ⊢ r ∷ Sig Θ → Suffix Θ k Ω → Γ ⊢ γ ⇒ Δ →
    Σ[ Ξ ∈ Context ] (Ξ ⊢ₜ Ω ∈ᵤ u) × (Δ ⊢ prefix r k ⇒ Ξ) ×
      (Δ ⊢ dropFields r k ∷ Sig Ω [ prefix r k ]ₑ) ×
      (Γ ⊢ dropFields r k [ γ ]ₑ ≡ⱼ dropFields (r [ γ ]ₑ) k ∷ Sig Ω [ prefix r k ]ₑ [ γ ]ₑ)
  atSubst t p suffixHere g = let
      id = SbId (teleCtx t)
      x = tmTyConv' p (tyEqSubstId (tySig t))
    in _ , t , id , x , tmEqRefl (TmSubst x g)
  atSubst t p (suffixStep path) g with atSubst t p path g
  ... | _ , v@(TeleCons A tail) , d , r , eq = let
      x , y = observeAt v d (tmEqRefl r)
      ext = SbExt d (tyRussel A) (proj₁ (tmEqWf x))
    in _ , tail , ext , proj₁ (tmEqWf y) , proj₂ (observeSubst v d r g eq)

TmEqProjSubst : Δ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ Ω) → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Proj r k [ γ ]ₑ ≡ⱼ Proj (r [ γ ]ₑ) k ∷ A [ prefix r k ]ₑ [ γ ]ₑ
TmEqProjSubst {Θ = Θ} p path g = let
    _ , t = sigInversion Θ (tmWfTy p)
    _ , v , d , r , eq = atSubst t p path g
  in proj₁ (observeSubst v d r g eq)

TmEqTailSubst : Δ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ Ω) → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Tail r k [ γ ]ₑ ≡ⱼ Tail (r [ γ ]ₑ) k ∷ Sig (Ω [ prefix r (suc k) ]ₜ) [ γ ]ₑ
TmEqTailSubst {Θ = Θ} p path g with atSubst (proj₂ (sigInversion Θ (tmWfTy p))) p path g
... | _ , v@(TeleCons A tail) , d , r , eq = let
    x = proj₁ (tmEqWf (proj₁ (observeAt v d (tmEqRefl r))))
    view = sigSubst tail (SbExt d (tyRussel A) x)
  in TmEqConv (proj₂ (observeSubst v d r g eq)) (tyEqSubst₁ view g)
