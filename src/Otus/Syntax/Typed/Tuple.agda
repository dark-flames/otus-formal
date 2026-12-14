{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Typed.Tuple where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Syntax.Typed.Base
open import Otus.Syntax.Typed.Properties
open import Otus.Syntax.Typed.Telescope

open Product

private
  variable
    ι : Stage
    Γ Δ Ξ : Context
    Θ Ω Ψ : Tele ι
    A B C D E F a b r s : Entry ι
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
  (HasField Θ → Γ ⊢ Snd r ≡ⱼ Snd s ∷ Sig Θ [ γ ◀ Fst r ]ₑ)
observeAt (TeleCons A (TeleEmpty _)) g eq = let
    D = tyRussel A
    D′ = tySubst D g
    e = TmEqConv eq (tyEqSig₁Subst D g)
    head = TmEqFst₁ D′ e
  in head , λ ()
observeAt (TeleCons A t@(TeleCons _ _)) g eq = let
    D = tyRussel A
    C = tySig t
    D′ = tySubst D g
    C′ = tySubst C (liftSb g D)
    e = TmEqConv eq (tyEqSigmaSubst D C g)
    head = TmEqFst D′ C′ e
    tail = instantiateFamily g D C (proj₁ (tmEqWf head))
  in head , λ _ → TmEqConv (TmEqSnd D′ C′ e) tail

-- A lookup path certifies the bound. Each step grows the context
-- and the substitution by one projected field.
record Focus {ι : Stage} (Γ : Context) (γ : Substitution) (r s : Entry ι) (Θ : Tele ι) (u : Universe) : Set where
  constructor focus
  field
    {base} : Context
    remaining : base ⊢ₜ Θ ∈ᵤ u
    arguments : Γ ⊢ γ ⇒ base
    slices : Γ ⊢ r ≡ⱼ s ∷ Sig Θ [ γ ]ₑ

private
  stepFocus : Focus Γ γ r s (A ▷ B ▷ Θ) u →
    Focus Γ (γ ◀ Fst r) (Snd r) (Snd s) (B ▷ Θ) u
  stepFocus (focus v@(TeleCons A tail) g pair) = let
      x , y = observeAt v g pair
    in focus tail (SbExt g (tyRussel A) (proj₁ (tmEqWf x))) (y hasField)

  focusAt : Γ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ r ≡ⱼ s ∷ Sig Θ → Suffix Θ k (A ▷ Ω) →
    Focus Γ (prefix r k) (dropFields r k) (dropFields s k) (A ▷ Ω) u
  focusAt t eq suffixHere = focus t (SbId (teleCtx t)) (tmEqConv' eq (tyEqSubstId (tySig t)))
  focusAt t eq (suffixStep path) = stepFocus (focusAt t eq path)

  -- Expose exactly the outer Σ. The remaining fields can depend on
  -- the dropped prefix and the new head.
  repackEta : Δ ⊢ₜ (A ▷ B ▷ Θ) ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Γ ⊢ r ∷ Sig (A ▷ B ▷ Θ) [ γ ]ₑ →
    Γ ⊢ r ≡ⱼ repack r ∷ Sig (A ▷ B ▷ Θ) [ γ ]ₑ
  repackEta (TeleCons A t) g p = let
      D = tyRussel A
      C = tySig t
      view = tyEqSigmaSubst D C g
    in tmEqConv' (TmEqSigmaEta (tySubst D g) (tySubst C (liftSb g D)) (TmTyConv p view)) view

  repackEq : Focus Γ γ r s (A ▷ B ▷ Θ) u →
    Γ ⊢ repack r ≡ⱼ repack s ∷ Sig ((A ▷ B ▷ Θ) [ γ ]ₜ)
  repackEq (focus v g e) = let
      p , q = tmEqWf e
      step = TmEqTrans (TmEqSym (repackEta v g p)) (TmEqTrans e (repackEta v g q))
    in TmEqConv step (sigSubst v g)

TmEqProj : Γ ⊢ r ≡ⱼ s ∷ Sig Θ → Suffix Θ k (A ▷ Ω) →
  Γ ⊢ Proj r k ≡ⱼ Proj s k ∷ A [ prefix r k ]ₑ
TmEqProj {Θ = Θ} eq path = let
    _ , t = sigInversion Θ (tmEqWfTy eq)
    focus v g pair = focusAt t eq path
  in proj₁ (observeAt v g pair)

-- The path includes the field being skipped and at least two after
-- it, i.e. k + 3 ≤ the source length, at either stage.
TmEqTail : Γ ⊢ r ≡ⱼ s ∷ Sig Θ → Suffix Θ k (A ▷ B ▷ C ▷ Ω) →
  Γ ⊢ Tail r k ≡ⱼ Tail s k ∷ Sig ((B ▷ C ▷ Ω) [ prefix r (suc k) ]ₜ)
TmEqTail {Θ = Θ} eq path =
  repackEq (focusAt (proj₂ (sigInversion Θ (tmEqWfTy eq))) eq (suffixStep path))

TmProj : Γ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ Ω) → Γ ⊢ Proj r k ∷ A [ prefix r k ]ₑ
TmProj r path = proj₁ (tmEqWf (TmEqProj (tmEqRefl r) path))

TmTail : Γ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ B ▷ C ▷ Ω) →
  Γ ⊢ Tail r k ∷ Sig ((B ▷ C ▷ Ω) [ prefix r (suc k) ]ₜ)
TmTail r path = proj₁ (tmEqWf (TmEqTail (tmEqRefl r) path))

-- Exact numeric interfaces for callers that know only the length.
-- Suffix still supplies the dependent result type in TmProj and TmTail.
private
  locate : (Θ : Tele ι) → ∀ k j → k + j ≤ len Θ →
    Σ[ Ω ∈ Tele ι ] Suffix Θ k Ω × (j ≤ len Ω)
  locate Θ zero j bound = Θ , suffixHere , bound
  locate Θ (suc k) j bound rewrite PropositionalEq.≡-sym (+-suc k j) with locate Θ k (suc j) bound
  ... | _ ▷ Ω , path , s≤s rest = Ω , suffixStep path , rest

projAt : Γ ⊢ r ∷ Sig Θ → k + 1 ≤ len Θ → Σ[ T ∈ Entry ι ] Γ ⊢ Proj r k ∷ T
projAt {Θ = Θ} {k} p bound with locate Θ k 1 bound
... | _ ▷ _ , path , s≤s _ = _ , TmProj p path

tailAt : Γ ⊢ r ∷ Sig Θ → k + 3 ≤ len Θ → Σ[ T ∈ Entry ι ] Γ ⊢ Tail r k ∷ T
tailAt {Θ = Θ} {k} p bound with locate Θ k 3 bound
... | _ ▷ _ ▷ _ ▷ _ , path , s≤s (s≤s (s≤s _)) = _ , TmTail p path

-- The η expansion really is a record in the metatheory. This lemma
-- includes the empty telescope, unlike the judgmental η rule below.
projectionFields : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ prefix r k ⇒ Δ →
  (HasField Θ → Γ ⊢ dropFields r k ∷ Sig Θ [ prefix r k ]ₑ) → Fields Γ (prefix r k) Θ (projections r k Θ)
projectionFields (TeleEmpty _) g _ = nil (sbWfCtx g)
projectionFields {r = r} {k} t@(TeleCons A tail) g p = let
    x , y = observeAt t g (tmEqRefl (p hasField))
    a = proj₁ (tmEqWf x)
    ext = SbExt g (tyRussel A) a
  in cons a (projectionFields {r = r} {k = suc k} tail ext (λ h → proj₁ (tmEqWf (y h))))

asProjections : Γ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ r ∷ Sig Θ → Γ ⊢ᵣ projections r 0 Θ ∷ Θ
asProjections {r = r} t p = recAt t (projectionFields {r = r} {k = 0} t (SbId (teleCtx t))
  (λ _ → tmTyConv' p (tyEqSubstId (tySig t))))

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

private
  literal : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ (A ▷ Θ) (a ▹ xs) →
    (Γ ⊢ Fst (Tuple (a ▹ xs)) ≡ⱼ a ∷ A [ γ ]ₑ) ×
    (HasField Θ → Γ ⊢ Snd (Tuple (a ▹ xs)) ≡ⱼ Tuple xs ∷ Sig Θ [ γ ◀ a ]ₑ)
  literal (TeleCons A (TeleEmpty _)) g (cons a (nil _)) =
    TmEqFst₁Beta a , λ ()
  literal (TeleCons A t@(TeleCons _ _)) g (cons a xs@(cons _ _)) = let
      D = tyRussel A
      C = tySig t
      D′ = tySubst D g
      C′ = tySubst C (liftSb g D)
      conv = instantiateFamily g D C a
      b = tmTyConv' (tupleAt t (SbExt g D a) xs) conv
    in TmEqFstBeta D′ C′ a b , λ _ → TmEqConv (TmEqSndBeta D′ C′ a b) conv

module _ where
  -- When the original term is a literal, β replaces each projected
  -- prefix by its actual fields before descending into the suffix.
  betaStep : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ (A ▷ Θ) (a ▹ xs) →
    Γ ⊢ r ≡ⱼ Tuple (a ▹ xs) ∷ Sig (A ▷ Θ) [ γ ]ₑ →
    (Γ ⊢ Fst r ≡ⱼ a ∷ A [ γ ]ₑ) × (HasField Θ → Γ ⊢ Snd r ≡ⱼ Tuple xs ∷ Sig Θ [ γ ◀ a ]ₑ)
  betaStep t@(TeleCons A tail) g xs eq = let
      x , y = observeAt t g eq
      l , m = literal t g xs
      head = TmEqTrans x l
      ext = SbExt g (tyRussel A) (proj₁ (tmEqWf head))
      step = SbEqExt (sbEqRefl g) (tyRussel A) head
      conv = tyEqSubst₂ (tySig tail) ext step
    in head , λ h → TmEqTrans (TmEqConv (y h) conv) (m h)

private
  record LiteralAt {ι : Stage} (Γ : Context) (γ : Substitution) (r : Entry ι) (xs : Rec ι) (Θ : Tele ι) (u : Universe) : Set where
    constructor literalAt
    field
      {base} : Context
      tele : base ⊢ₜ Θ ∈ᵤ u
      sub : Γ ⊢ γ ⇒ base
      fields : Fields Γ γ Θ xs
      value : Γ ⊢ r ≡ⱼ Tuple xs ∷ Sig Θ [ γ ]ₑ

  literalFocus : Γ ⊢ₜ Θ ∈ᵤ u → Fields Γ idₛ Θ xs → Suffix Θ k (A ▷ Ω) → RecSuffix xs k γ ys →
    LiteralAt Γ γ (dropFields (Tuple xs) k) ys (A ▷ Ω) u
  literalFocus t xs suffixHere rstart = let id = SbId (teleCtx t)
    in literalAt t id xs (tmEqRefl (tupleAt t id xs))
  literalFocus t xs (suffixStep path) (rnext pos) with literalFocus t xs path pos
  ... | literalAt v@(TeleCons A tail) g fs@(cons a ys) eq =
    literalAt tail (SbExt g (tyRussel A) a) ys (proj₂ (betaStep v g fs eq) hasField)

ProjBeta : Γ ⊢ᵣ xs ∷ Θ → Suffix Θ k (A ▷ Ω) → RecSuffix xs k γ (a ▹ ys) →
  Γ ⊢ Proj (Tuple xs) k ≡ⱼ a ∷ A [ γ ]ₑ
ProjBeta (recAt t xs) path pos = let literalAt v g fs eq = literalFocus t xs path pos
  in proj₁ (betaStep v g fs eq)

TailBeta : Γ ⊢ᵣ xs ∷ Θ → Suffix Θ k (A ▷ B ▷ C ▷ Ω) → RecSuffix xs k γ (a ▹ ys) →
  Γ ⊢ Tail (Tuple xs) k ≡ⱼ Tuple ys ∷ Sig ((B ▷ C ▷ Ω) [ γ ◀ a ]ₜ)
TailBeta (recAt t xs) path pos with literalFocus t xs (suffixStep path) (rnext pos)
... | literalAt v g _ eq = let
    eta = repackEta v g (proj₁ (tmEqWf eq))
  in TmEqConv (TmEqTrans (TmEqSym eta) eq) (sigSubst v g)

private
  -- Follow a second path with the original prefix on the left and
  -- the η-expanded slice on the right. Both paths remain in bounds.
  sliceAt : Γ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ r ∷ Sig Θ → Suffix Θ i (A ▷ B ▷ C ▷ Ω) →
    Focus Γ (prefix r (suc i)) (dropFields r (suc i)) (Tail r i) (B ▷ C ▷ Ω) u
  sliceAt t p path with focusAt t (tmEqRefl p) (suffixStep path)
  ... | focus v g eq = focus v g (repackEta v g (proj₁ (tmEqWf eq)))

  continueAt : Focus Γ (prefix r i) (dropFields r i) s Θ u → Suffix Θ j (A ▷ Ω) →
    Focus Γ (prefix r (i + j)) (dropFields r (i + j)) (dropFields s j) (A ▷ Ω) u
  continueAt {i = i} f suffixHere rewrite +-identityʳ i = f
  continueAt {r = r} {i = i} f (suffixStep {k = j} path) rewrite +-suc i j =
    stepFocus (continueAt {r = r} {i = i} f path)

-- On a legal slice the outer pair expansion preserves the original
-- chain of second projections, even on a neutral record.
TailDrop : Γ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ B ▷ C ▷ Ω) →
  Γ ⊢ Tail r k ≡ⱼ dropFields r (suc k) ∷ Sig ((B ▷ C ▷ Ω) [ prefix r (suc k) ]ₜ)
TailDrop {Θ = Θ} p path = let
    _ , t = sigInversion Θ (tmWfTy p)
    focus v g eq = sliceAt t p path
  in TmEqSym (TmEqConv eq (sigSubst v g))

TmEqTailProj : Γ ⊢ r ∷ Sig Θ → Suffix Θ i (A ▷ B ▷ C ▷ Ω) → Suffix (B ▷ C ▷ Ω) j (D ▷ Ψ) →
  Γ ⊢ Proj (Tail r i) j ≡ⱼ Proj r (suc i + j) ∷ D [ prefix r (suc i + j) ]ₑ
TmEqTailProj {r = r} {Θ} {i} p path pos = let
    _ , t = sigInversion Θ (tmWfTy p)
    focus v g eq = continueAt {r = r} {i = suc i} (sliceAt t p path) pos
  in TmEqSym (proj₁ (observeAt v g eq))

TmEqTailTail : Γ ⊢ r ∷ Sig Θ → Suffix Θ i (A ▷ B ▷ C ▷ Ω) → Suffix (B ▷ C ▷ Ω) j (D ▷ E ▷ F ▷ Ψ) →
  Γ ⊢ Tail (Tail r i) j ≡ⱼ Tail r (suc i + j) ∷ Sig ((E ▷ F ▷ Ψ) [ prefix r (suc (suc i + j)) ]ₜ)
TmEqTailTail {r = r} {Θ} {i} p path pos = let
    _ , t = sigInversion Θ (tmWfTy p)
    at = continueAt {r = r} {i = suc i} (sliceAt t p path) pos
  in TmEqSym (repackEq (stepFocus at))

module _ where
  -- Push a substitution through both observations at once. When the
  -- remaining shape is binary, FstSubst changes the type of Snd.
  observeSubst : Ξ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Δ ⊢ δ ⇒ Ξ → Δ ⊢ r ∷ Sig (A ▷ Θ) [ δ ]ₑ →
    Γ ⊢ γ ⇒ Δ → Γ ⊢ r [ γ ]ₑ ≡ⱼ s ∷ Sig (A ▷ Θ) [ δ ]ₑ [ γ ]ₑ →
    (Γ ⊢ Fst r [ γ ]ₑ ≡ⱼ Fst s ∷ A [ δ ]ₑ [ γ ]ₑ) ×
    (HasField Θ → Γ ⊢ Snd r [ γ ]ₑ ≡ⱼ Snd s ∷ Sig Θ [ δ ◀ Fst r ]ₑ [ γ ]ₑ)
  observeSubst (TeleCons A (TeleEmpty _)) d p g eq = let
      D = tyRussel A
      D′ = tySubst D d
      view = tyEqSig₁Subst D d
      q = TmTyConv p view
      change = TmEqConv eq (tyEqSubst₁ view g)
      step = TmEqConv change (tyEqSig₁Subst D′ g)
      D″ = tySubst D′ g
      first = TmEqTrans (TmEqFst₁Subst D′ q g) (TmEqFst₁ D″ step)
    in first , λ ()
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
    in first , λ _ → TmEqConv tail (tyEqSubst₁ (instantiateFamily d D C f) g)

private
  atSubst : Δ ⊢ₜ Θ ∈ᵤ u → Δ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ Ω) → Γ ⊢ γ ⇒ Δ →
    Σ[ Ξ ∈ Context ] (Ξ ⊢ₜ (A ▷ Ω) ∈ᵤ u) × (Δ ⊢ prefix r k ⇒ Ξ) ×
      (Δ ⊢ dropFields r k ∷ Sig (A ▷ Ω) [ prefix r k ]ₑ) ×
      (Γ ⊢ dropFields r k [ γ ]ₑ ≡ⱼ dropFields (r [ γ ]ₑ) k ∷ Sig (A ▷ Ω) [ prefix r k ]ₑ [ γ ]ₑ)
  atSubst t p suffixHere g = let
      id = SbId (teleCtx t)
      x = tmTyConv' p (tyEqSubstId (tySig t))
    in _ , t , id , x , tmEqRefl (TmSubst x g)
  atSubst t p (suffixStep path) g with atSubst t p path g
  ... | _ , v@(TeleCons A tail) , d , r , eq = let
      x , y = observeAt v d (tmEqRefl r)
      ext = SbExt d (tyRussel A) (proj₁ (tmEqWf x))
    in _ , tail , ext , proj₁ (tmEqWf (y hasField)) , proj₂ (observeSubst v d r g eq) hasField

TmEqProjSubst : Δ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ Ω) → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Proj r k [ γ ]ₑ ≡ⱼ Proj (r [ γ ]ₑ) k ∷ A [ prefix r k ]ₑ [ γ ]ₑ
TmEqProjSubst {Θ = Θ} p path g = let
    _ , t = sigInversion Θ (tmWfTy p)
    _ , v , d , r , eq = atSubst t p path g
  in proj₁ (observeSubst v d r g eq)

TmEqTailSubst : Δ ⊢ r ∷ Sig Θ → Suffix Θ k (A ▷ B ▷ C ▷ Ω) → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Tail r k [ γ ]ₑ ≡ⱼ Tail (r [ γ ]ₑ) k ∷ Sig ((B ▷ C ▷ Ω) [ prefix r (suc k) ]ₜ) [ γ ]ₑ
TmEqTailSubst {Θ = Θ} p path g = let
    _ , t = sigInversion Θ (tmWfTy p)
    _ , v , d , x , eq = atSubst t p (suffixStep path) g
    left = tmEqSubst₁ (repackEta v d x) g
    view = tyEqSubstSubst (tySig v) d g
    right = repackEta v (SbComp d g) (TmTyConv (proj₂ (tmEqWf eq)) view)
    step = TmEqTrans (TmEqSym left) (TmEqTrans eq (tmEqConv' right view))
  in TmEqConv step (tyEqSubst₁ (sigSubst v d) g)
