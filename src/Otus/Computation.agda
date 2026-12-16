{-# OPTIONS --without-K --safe #-}
module Otus.Computation where

open import Otus.Utils
open import Otus.Syntax

open Otus.Syntax public using (len; liftₜ; liftTele)

open Product
open PropositionalEq using (_≡_; refl; cong; ≡-trans; ≡-sym)

private
  variable
    Γ Δ Ξ : Context
    Θ Ω : Tele 𝕞
    A B a b r s : Val
    t t′ f h X Y : Comp
    xs ys : Rec 𝕞
    γ δ σ : Substitution
    u v : Universe

width : Rec 𝕞 → ℕ
width εᵣ = 0
width (a ▹ xs) = suc (width xs)

arity : Fields Γ γ Θ xs → width xs ≡ len Θ
arity (nil _) = refl
arity (cons _ xs) = cong suc (arity xs)

private
  step : ∀ n → n + 1 ≡ suc n
  step n = ≡-trans (+-suc n 0) (cong suc (+-identityʳ n))

  dropCons : Γ ⊢ A → Γ ◁ A ⊢ₜ Θ ∈ᵤ u →
    Γ ◁ A ◁ₜ Θ ⊢ drop 1 ∘ drop (len Θ) ≡ⱼ drop (suc (len Θ)) ⇒ Γ
  dropTele : Γ ⊢ₜ Θ ∈ᵤ u → Γ ◁ₜ Θ ⊢ drop (len Θ) ⇒ Γ

  dropCons {Θ = Θ} A t = let d , e = dropCompEq (display A) (dropTele t)
    in SbEqTrans e (sbEqDrop d (step (len Θ)))

  dropTele (TeleEmpty wf) = SbId wf
  dropTele (TeleCons A t) = proj₂ (sbEqWf (dropCons (tyRussel A) t))

  -- Extending by all fields is a section of the telescope display.
  cancel : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → Fields Γ γ Θ xs →
    Γ ⊢ drop (len Θ) ∘ (γ ◀ᵣ xs) ≡ⱼ γ ⇒ Δ
  cancel (TeleEmpty wf) g (nil _) = SbEqIdₗ (SbId wf) g
  cancel (TeleCons A t) g (cons a xs) = let
      D = tyRussel A
      ext = SbExt g D a
      full = extendFields t ext xs
      d = display D
      split = sbEqComp₁ (SbEqSym (dropCons D t)) full
      assoc = SbEqCompAssoc d (dropTele t) full
      rest = sbEqComp₂ d (cancel t ext xs)
    in SbEqTrans split (SbEqTrans assoc (SbEqTrans rest (SbEqDropExt d ext)))

forgetFields : Γ ⊢ X → Γ ⊢ᵣ xs ∷ Θ →
  Γ ⊢ X [ drop (len Θ) ]ₑ [ idₛ ◀ᵣ xs ]ₑ ≡ⱼ X
forgetFields X (recAt t xs) = let
    id = SbId (teleCtx t)
    full = extendFields t id xs
    d = dropTele t
    c = tyEqSubst₂ X (SbComp d full) (cancel t id xs)
  in tyEqTrans (tyEqSubstSubst X d full) (tyEqTrans c (tyEqSubstId X))

-- A and Θ specify a nonempty list of results A ▷ Θ. The tag counts
-- the remaining fields. A one-result computation returns its value
-- directly. More results share the dependent representation of Sig,
-- but keep their arity even when the single value is itself a Sig.
Payload : Val → Tele 𝕞 → Val
Payload A εₜ = A
Payload A (B ▷ Θ) = Sig (A ▷ B ▷ Θ)

pack : Val → Rec 𝕞 → Val
pack a εᵣ = a
pack a (b ▹ xs) = Tuple (a ▹ b ▹ xs)

F : Val → Tele 𝕞 → Comp
F A Θ = Free (len Θ) (Payload A Θ)

Return : Val → Rec 𝕞 → Comp
Return a xs = Ret (width xs) (pack a xs)

payload : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ Payload A Θ ∈ᵤ u
payload (TeleCons A (TeleEmpty _)) = A
payload t@(TeleCons _ (TeleCons _ _)) = TmSig t

packed : Γ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) → Γ ⊢ pack a xs ∷ Payload A Θ
packed r@(recAt (TeleCons _ (TeleEmpty _)) (cons _ (nil _))) = proj₁ (recInversion r)
packed r@(recAt (TeleCons _ (TeleCons _ _)) (cons _ (cons _ _))) = TmTuple r

TmF : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ F A Θ ∈ᵤ u
TmF t = TmFree (payload t)

TmReturn : Γ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) → Γ ⊢ Return a xs ∷ F A Θ
TmReturn r@(recAt t (cons _ xs)) rewrite arity xs = TmRet (packed r)

-- Install all projections simultaneously. The accumulator γ already
-- accounts for the preceding fields. The empty case ignores r:
-- a singleton contributes its first field and no second projection.
unpack : Tele 𝕞 → Substitution → Val → Substitution
unpack εₜ γ r = γ
unpack (A ▷ Θ) γ r = unpack Θ (γ ◀ Fst r) (Snd r)

private
  unpacked : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ⇒ Δ → (HasField Θ → Γ ⊢ r ∷ Sig Θ [ γ ]ₑ) →
    (Γ ⊢ unpack Θ γ r ⇒ Δ ◁ₜ Θ) ×
    (Γ ⊢ drop (len Θ) ∘ unpack Θ γ r ≡ⱼ γ ⇒ Δ)
  unpacked (TeleEmpty wf) g _ = g , SbEqIdₗ (SbId wf) g
  unpacked t@(TeleCons A tail) g r = let
      D = tyRussel A
      a , b = observeAt t g (tmEqRefl (r hasField))
      ext = SbExt g D (proj₁ (tmEqWf a))
      full , c = unpacked tail ext (λ h → proj₁ (tmEqWf (b h)))
      d = display D
      split = sbEqComp₁ (SbEqSym (dropCons D tail)) full
      assoc = SbEqCompAssoc d (dropTele tail) full
    in full , SbEqTrans split (SbEqTrans assoc (SbEqTrans (sbEqComp₂ d c) (SbEqDropExt d ext)))

  unpackAfter : Ξ ⊢ₜ Θ ∈ᵤ u → Δ ⊢ δ ⇒ Ξ → (HasField Θ → Δ ⊢ r ∷ Sig Θ [ δ ]ₑ) → Γ ⊢ γ ⇒ Δ →
    Γ ⊢ δ ∘ γ ≡ⱼ σ ⇒ Ξ → (HasField Θ → Γ ⊢ r [ γ ]ₑ ≡ⱼ s ∷ Sig Θ [ δ ]ₑ [ γ ]ₑ) →
    Γ ⊢ unpack Θ δ r ∘ γ ≡ⱼ unpack Θ σ s ⇒ Ξ ◁ₜ Θ
  unpackAfter (TeleEmpty _) d r g base eq = base
  unpackAfter t@(TeleCons A tail) d r g base eq = let
      D = tyRussel A
      x , y = observeAt t d (tmEqRefl (r hasField))
      a , b = observeSubst t d (r hasField) g (eq hasField)
      ext = SbExt d D (proj₁ (tmEqWf x))
      head = SbEqExt base D (TmEqConv a (tyEqSubstSubst D d g))
      base′ = SbEqTrans (SbEqExtComp ext g) head
    in unpackAfter tail ext (λ h → proj₁ (tmEqWf (y h))) g base′ b

  unpackLiteral : Δ ⊢ₜ Θ ∈ᵤ u → Γ ⊢ γ ≡ⱼ δ ⇒ Δ → Fields Γ δ Θ xs →
    (HasField Θ → Γ ⊢ r ≡ⱼ Tuple xs ∷ Sig Θ [ δ ]ₑ) → Γ ⊢ unpack Θ γ r ≡ⱼ δ ◀ᵣ xs ⇒ Δ ◁ₜ Θ
  unpackLiteral (TeleEmpty _) base (nil _) _ = base
  unpackLiteral t@(TeleCons A tail) base fs@(cons a xs) eq = let
      D = tyRussel A
      g , d = sbEqWf base
      x , y = betaStep t d fs (eq hasField)
      base′ = SbEqExt base D (tmEqConv' x (tyEqSubst₂ D g base))
    in unpackLiteral tail base′ xs y

-- A body originally in Γ ◁ₜ (A ▷ Θ) now runs in Γ ◁ Payload A Θ.
spread : Val → Tele 𝕞 → Substitution
spread A εₜ = idₛ
spread A (B ▷ Θ) = unpack (A ▷ B ▷ Θ) (drop 1) (Var 0)

spreadTyped : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u →
  (Γ ◁ Payload A Θ ⊢ spread A Θ ⇒ Γ ◁ₜ (A ▷ Θ)) ×
  (Γ ◁ Payload A Θ ⊢ drop (suc (len Θ)) ∘ spread A Θ ≡ⱼ drop 1 ⇒ Γ)
spreadTyped t@(TeleCons A (TeleEmpty wf)) = SbId wf , SbEqIdᵣ (display (tyRussel A)) (SbId wf)
spreadTyped t@(TeleCons _ (TeleCons _ _)) = unpacked t (display (tySig t)) (λ _ → TmVarᶻ (tySig t))

spreadBeta : Γ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) →
  Γ ⊢ spread A Θ ∘ (idₛ ◀ pack a xs) ≡ⱼ idₛ ◀ᵣ (a ▹ xs) ⇒ Γ ◁ₜ (A ▷ Θ)
spreadBeta r@(recAt (TeleCons A (TeleEmpty wf)) (cons _ (nil _))) =
  SbEqIdₗ (SbId wf) (section (tyRussel A) (packed r))
spreadBeta r@(recAt t@(TeleCons _ (TeleCons _ _)) fs@(cons _ (cons _ _))) = let
    id = SbId (teleCtx t)
    D = tySig t
    wk = display D
    var = TmVarᶻ D
    sec = section D (TmTuple r)
    start = unpackAfter t wk (λ _ → var) sec (SbEqDropExt wk sec) (λ _ → TmEqSubstVarExt var sec)
    end = unpackLiteral t (sbEqRefl id) fs (λ _ → tmEqRefl (tupleAt t id fs))
  in SbEqTrans start end

Let : Val → Tele 𝕞 → Comp → Comp → Comp → Comp
Let A Θ X t h = Bind (len Θ) (Payload A Θ) X t (Lam meta (Thunk (h [ spread A Θ ]ₑ)))

private
  bodyType : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ X →
    Γ ◁ Payload A Θ ⊢ X [ drop (suc (len Θ)) ]ₑ [ spread A Θ ]ₑ ≡ⱼ X [ drop 1 ]ₑ
  bodyType t X = let
      d = dropTele t
      g , c = spreadTyped t
    in tyEqTrans (tyEqSubstSubst X d g) (tyEqSubst₂ X (SbComp d g) c)

  body : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ X →
    Γ ◁ₜ (A ▷ Θ) ⊢ h ∷ X [ drop (suc (len Θ)) ]ₑ →
    Γ ◁ Payload A Θ ⊢ h [ spread A Θ ]ₑ ∷ X [ drop 1 ]ₑ
  body t X b = TmTyConv (TmSubst b (proj₁ (spreadTyped t))) (bodyType t X)

TmLet : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ t ∷ F A Θ → Γ ⊢ X →
  Γ ◁ₜ (A ▷ Θ) ⊢ h ∷ X [ drop (suc (len Θ)) ]ₑ →
  Γ ⊢ Let A Θ X t h ∷ X
TmLet t f X b = TmBind (tyRussel (payload t)) X f (TmLam (TmThunk (body t X b)))

-- Consume the producer, apply the continuation and force the result. The
-- composed substitution recovers the individual arguments in order.
LetBeta : Γ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) → Γ ⊢ X →
  Γ ◁ₜ (A ▷ Θ) ⊢ h ∷ X [ drop (suc (len Θ)) ]ₑ →
  Γ ⊢ Let A Θ X (Return a xs) h ≡ⱼ h [ idₛ ◀ᵣ (a ▹ xs) ]ₑ ∷ X
LetBeta r@(recAt t (cons _ xs)) X b rewrite arity xs = let
    D = tyRussel (payload t)
    arg = packed r
    sec = section D arg
    g = proj₁ (spreadTyped t)
    b′ = body t X b
    consume = TmEqBindBeta D X arg (TmLam (TmThunk b′))
    apply = TmEqTrans (TmEqPiBeta D (TmThunk b′) arg) (TmEqThunkSubst b′ sec)
    force = TmEqForce X (TmEqConv apply (forgetSuspendedArg D X arg))
    resume = TmEqConv (TmEqForceBeta (TmSubst b′ sec)) (forgetArg D X arg)
    comp = TmEqSubstSubst b g sec
    ext = spreadBeta r
    coe = tyEqTrans (tyEqSubst₂ (tmWfTy b) (SbComp g sec) ext) (forgetFields X r)
    reduce = TmEqConv (TmEqTrans comp (tmEqSubst₂ b ext)) coe
  in TmEqTrans consume (TmEqTrans force (TmEqTrans resume reduce))

LetReduct : Γ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) → Γ ⊢ X →
  Γ ◁ₜ (A ▷ Θ) ⊢ h ∷ X [ drop (suc (len Θ)) ]ₑ →
  Γ ⊢ h [ idₛ ◀ᵣ (a ▹ xs) ]ₑ ∷ X
LetReduct r@(recAt t xs) X b =
  TmTyConv (TmSubst b (extendFields t (SbId (teleCtx t)) xs)) (forgetFields X r)

-- Simultaneous congruence and reindexing. The arity tag belongs to
-- the telescope shape and is independent of its representatives.
private
  lenEq : TeleEq Γ Θ Ω → len Θ ≡ len Ω
  lenEq (teEmpty _) = refl
  lenEq (teCons _ p) = cong suc (lenEq p)

  lenSub : ∀ Θ γ → len (Θ [ γ ]ₜ) ≡ len Θ
  lenSub εₜ γ = refl
  lenSub (A ▷ Θ) γ = cong suc (lenSub Θ (lift 𝕞 γ))

  widthSub : ∀ xs γ → width (xs [ γ ]ᵣ) ≡ width xs
  widthSub εᵣ γ = refl
  widthSub (a ▹ xs) γ = cong suc (widthSub xs γ)

  widthEq : FieldsEq Γ γ Θ xs ys → width xs ≡ width ys
  widthEq (feNil _) = refl
  widthEq (feCons _ p) = cong suc (widthEq p)

  payloadCong : TeleEq Γ (A ▷ Θ) (B ▷ Ω) → Γ ⊢ Payload A Θ ≡ⱼ Payload B Ω
  payloadCong (teCons e (teEmpty _)) = e
  payloadCong e@(teCons _ (teCons _ _)) = sigCong e

  packCong : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → FieldsEq Γ idₛ (A ▷ Θ) (a ▹ xs) (b ▹ ys) →
    Γ ⊢ pack a xs ≡ⱼ pack b ys ∷ Payload A Θ
  packCong (TeleCons A _) (feCons e (feNil _)) = TmEqConv e (tyEqSubstId (tyRussel A))
  packCong t e@(feCons _ (feCons _ _)) = TmEqTuple t e

  unpackEq : TeleEq Γ Θ Ω → ∀ γ r → unpack Θ γ r ≡ unpack Ω γ r
  unpackEq (teEmpty _) γ r = refl
  unpackEq (teCons _ e) γ r = unpackEq e (γ ◀ Fst r) (Snd r)

  spreadEq : TeleEq Γ (A ▷ Θ) (B ▷ Ω) → spread A Θ ≡ spread B Ω
  spreadEq (teCons _ (teEmpty _)) = refl
  spreadEq e@(teCons _ (teCons _ _)) = unpackEq e (drop 1) (Var 0)

tyEqF : TeleEq Γ (A ▷ Θ) (B ▷ Ω) → Γ ⊢ F A Θ ≡ⱼ F B Ω
tyEqF e@(teCons _ p) rewrite lenEq p = tyEqFree (payloadCong e)

TmEqReturn : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → FieldsEq Γ idₛ (A ▷ Θ) (a ▹ xs) (b ▹ ys) →
  Γ ⊢ Return a xs ≡ⱼ Return b ys ∷ F A Θ
TmEqReturn t e@(feCons _ p) rewrite ≡-sym (widthEq p) | arity (fieldsLeft p) = TmEqRet (packCong t e)

TmEqLet : Γ ⊢ₜ (A ▷ Θ) ∈ᵤ u → TeleEq Γ (A ▷ Θ) (B ▷ Ω) →
  Γ ⊢ t ≡ⱼ t′ ∷ F A Θ → Γ ⊢ X ≡ⱼ Y →
  Γ ◁ₜ (A ▷ Θ) ⊢ f ≡ⱼ h ∷ X [ drop (suc (len Θ)) ]ₑ →
  Γ ⊢ Let A Θ X t f ≡ⱼ Let B Ω Y t′ h ∷ X
TmEqLet t e@(teCons _ p) a x b rewrite ≡-sym (lenEq p) | ≡-sym (spreadEq e) = let
    eq = tmEqSubst₁ b (proj₁ (spreadTyped t))
    cont = TmEqLam (TmEqThunk (TmEqConv eq (bodyType t (proj₁ (tyEqWf x)))))
  in TmEqBind (payloadCong e) x a cont

private
  payloadSub : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ γ ⇒ Δ →
    Γ ⊢ Payload A Θ [ γ ]ₑ ≡ⱼ Payload (A [ γ ]ₑ) (Θ [ lift 𝕞 γ ]ₜ) ∈ᵤ u
  payloadSub (TeleCons A (TeleEmpty _)) g = tmEqRefl (TmTyConv (TmSubst A g) (tyEqUSubst g))
  payloadSub t@(TeleCons _ (TeleCons _ _)) g = TmEqSigSubst t g

  packSub : Δ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) → Γ ⊢ γ ⇒ Δ →
    Γ ⊢ pack a xs [ γ ]ₑ ≡ⱼ pack (a [ γ ]ₑ) (xs [ γ ]ᵣ) ∷ Payload A Θ [ γ ]ₑ
  packSub r@(recAt _ (cons _ (nil _))) g = tmEqRefl (TmSubst (packed r) g)
  packSub r@(recAt _ (cons _ (cons _ _))) g = TmEqTupleSubst r g

TmEqFSubst : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ F A Θ [ γ ]ₑ ≡ⱼ F (A [ γ ]ₑ) (Θ [ lift 𝕞 γ ]ₜ) ∈ᵤ u
TmEqFSubst {Θ = Θ} {γ = γ} t g rewrite lenSub Θ (lift 𝕞 γ) =
  TmEqTrans (TmEqFreeSubst (payload t) g) (TmEqFree (payloadSub t g))

TmEqReturnSubst : Δ ⊢ᵣ (a ▹ xs) ∷ (A ▷ Θ) → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Return a xs [ γ ]ₑ ≡ⱼ Return (a [ γ ]ₑ) (xs [ γ ]ᵣ) ∷ F A Θ [ γ ]ₑ
TmEqReturnSubst {xs = xs} {γ = γ} r@(recAt t (cons _ rest)) g
  rewrite widthSub xs γ | arity rest =
  TmEqTrans (TmEqRetSubst (packed r) g)
    (tmEqConv' (TmEqRet (packSub r g)) (tyEqFreeSubst (tyRussel (payload t)) g))

private
  unpackLift : Ξ ⊢ₜ Θ ∈ᵤ u → Δ ⊢ γ ⇒ Ξ → Γ ⊢ δ ⇒ Δ → Γ ⊢ σ ≡ⱼ γ ∘ δ ⇒ Ξ →
    (HasField Θ → Γ ⊢ r ∷ Sig Θ [ σ ]ₑ) →
    Γ ⊢ unpack Θ σ r ≡ⱼ liftₜ Θ γ ∘ unpack (Θ [ γ ]ₜ) δ r ⇒ Ξ ◁ₜ Θ
  unpackLift (TeleEmpty _) g d e r = e
  unpackLift t@(TeleCons A tail) g d e r = let
      D = tyRussel A
      s = proj₁ (sbEqWf e)
      x , y = observeAt t s (tmEqRefl (r hasField))
      a = proj₁ (tmEqWf x)
      a′ = tmTyConv' (TmTyConv a (tyEqSubst₂ D s e)) (tyEqSubstSubst D g d)
      ext = SbExt d (tySubst D g) a′
      step′ = SbEqTrans (sbEqExt₁ e D a) (SbEqSym (liftPair g D d a′))
    in unpackLift tail (liftSb g D) ext step′ (λ h → proj₁ (tmEqWf (y h)))

  -- Reindexing the single payload and reindexing all the binders
  -- agree after expansion. Each projection crosses the lift 𝕞 once.
  spreadComm : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Γ ⊢ γ ⇒ Δ →
    Γ ◁ Payload A Θ [ γ ]ₑ ⊢ spread A Θ ∘ lift 𝕞 γ ≡ⱼ
      liftₜ (A ▷ Θ) γ ∘ spread (A [ γ ]ₑ) (Θ [ lift 𝕞 γ ]ₜ) ⇒ Δ ◁ₜ (A ▷ Θ)
  spreadComm (TeleCons A (TeleEmpty wf)) g = let
      l = liftSb g (tyRussel A)
    in SbEqTrans (SbEqIdₗ (SbId wf) l) (SbEqSym (SbEqIdᵣ l (SbId (sbWfCtx l))))
  spreadComm t@(TeleCons _ (TeleCons _ _)) g = let
      D = tySig t
      l = liftSb g D
      d = display (tySubst D g)
      var = TmVarᶻ D
      eq = TmEqSubstVarExt var l
      start = unpackAfter t (display D) (λ _ → var) l (liftDropComm g D) (λ _ → eq)
      arg = TmTyConv (proj₂ (tmEqWf eq)) (tyEqSubstSubst D (display D) l)
      arg′ = TmTyConv arg (tyEqSubst₂ D (SbComp (display D) l) (liftDropComm g D))
    in SbEqTrans start (unpackLift t g d (sbEqRefl (SbComp g d)) (λ _ → arg′))

  bodySub : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Δ ⊢ X →
    Δ ◁ₜ (A ▷ Θ) ⊢ h ∷ X [ drop (suc (len Θ)) ]ₑ → Γ ⊢ γ ⇒ Δ →
    Γ ⊢ Lam meta (Thunk (h [ spread A Θ ]ₑ)) [ γ ]ₑ ≡ⱼ
      Lam meta (Thunk (h [ liftₜ (A ▷ Θ) γ ]ₑ [ spread (A [ γ ]ₑ) (Θ [ lift 𝕞 γ ]ₜ) ]ₑ))
      ∷ Cont (Payload A Θ [ γ ]ₑ) (X [ γ ]ₑ)
  bodySub t X b g = let
      D = tyRussel (payload t)
      l = liftSb g D
      d = proj₁ (spreadTyped t)
      s = liftTele t g
      d′ = proj₁ (spreadTyped (teleSubst t g))
      E = tyEqRussel (payloadSub t g)
      eq = ctxEqExt₂ (sbWfCtx g) (tySubst D g) (proj₂ (tyEqWf E)) E
      d″ = sbStability (ctxEqSym eq) d′
      c = spreadComm t g
      B = tmWfTy b
      first = TmEqSubstSubst b d l
      mid = tmEqSubst₂ b c
      last = tmEqConv' (TmEqSym (TmEqSubstSubst b s d″)) (tyEqSubst₂ B (SbComp d l) c)
      coe = tyEqTrans (tyEqSym (tyEqSubstSubst B d l)) (tyEqSubst₁ (bodyType t X) l)
      eqBody = TmEqConv (TmEqTrans first (TmEqTrans mid last)) coe
      suspended = tmEqConv' (TmEqThunk eqBody) (tyEqUSuspend (tySubst X (display D)) l)
      fn = TmEqLam (TmEqTrans (TmEqThunkSubst (body t X b) l) suspended)
      push = TmEqLamSubst (TmLam (TmThunk (body t X b))) g
      together = TmEqTrans push (tmEqConv' fn (tyEqPiSubst (tyCont D X) g))
    in TmEqConv together (tyEqContSubst D X g)

TmEqLetSubst : Δ ⊢ₜ (A ▷ Θ) ∈ᵤ u → Δ ⊢ t ∷ F A Θ → Δ ⊢ X →
  Δ ◁ₜ (A ▷ Θ) ⊢ h ∷ X [ drop (suc (len Θ)) ]ₑ → Γ ⊢ γ ⇒ Δ →
  Γ ⊢ Let A Θ X t h [ γ ]ₑ ≡ⱼ
    Let (A [ γ ]ₑ) (Θ [ lift 𝕞 γ ]ₜ) (X [ γ ]ₑ) (t [ γ ]ₑ) (h [ liftₜ (A ▷ Θ) γ ]ₑ) ∷ X [ γ ]ₑ
TmEqLetSubst {Θ = Θ} {γ = γ} t f X b g rewrite lenSub Θ (lift 𝕞 γ) = let
    D = tyRussel (payload t)
    push = TmEqBindSubst D X f (TmLam (TmThunk (body t X b))) g
    fs = TmTyConv (TmSubst f g) (tyEqFreeSubst D g)
    eq = TmEqBind (tyEqRussel (payloadSub t g)) (tyEqRefl (tySubst X g))
                  (tmEqRefl fs) (bodySub t X b g)
  in TmEqTrans push eq
