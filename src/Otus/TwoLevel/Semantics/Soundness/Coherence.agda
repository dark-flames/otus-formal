{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Coherence where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.Semantics.Completeness.Relation.PER using (_~_∈ᵣ_; ~-left)
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.TwoLevel.Semantics.Completeness.Relation.Interpretation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Nat
open import Otus.TwoLevel.Semantics.Soundness.Weakening

open Related
open GluedTy
open GluedTm
open Layer using (PERUnivNat; PERUnivId; PERUnivLift; PERUnivSig₀; PERUnivSig₁; PERUnivSigma; PERU; PERF; PERUnivNe; PERUnivUniv; PERUnivPi)
open Unit
open Product
open PropositionalEq

private
  variable
    Γ : Context
    a A : Tm _
    i j m : ℕ
    T T′ W′ W′′ V V′ S S′ v w x y : Dom _

  Code : ℕ → ∀ {s} → Dom s → Dom s → Set
  Code i = PERUniv (univ i)

  El : ∀ {i s} {T : Dom s} {W′} → T ~ W′ ∈ᵣ Code i → Dom s → Dom s → Set
  El {i} = At.El (univ i)

  moveType : ∀ {i s} {T : Dom s} {W′ Γ A} → (e : T ~ W′ ∈ᵣ Code i) → TypeAt Γ A T → TypeAt Γ A W′
  moveType {i} e p {Δ} r = let
      B , l , eq = p r
      C , l′ , h = Readback.readType (univ i) e (ctxLength Δ)
      conv : ∀ {s} {T : Dom s} {k A B} → A ≡ B → ⌈ T ⌉ᵗʸ k ≡ᵣ A → ⌈ T ⌉ᵗʸ k ≡ᵣ B
      conv = λ { refl p → p }
    in B , conv (quoteTyCong refl refl l′ l) h , eq

  moveTerm : ∀ {i s} {T : Dom s} {W′ v w Γ a A} → (e : T ~ W′ ∈ᵣ Code i) → v ~ w ∈ᵣ El e →
    NormalAt Γ a A (↓ v ∷ T) → NormalAt Γ a A (↓ w ∷ W′)
  moveTerm {i} e vw p {Δ} r = let
      b , l , eq = p r
      c , l′ , h = Readback.readTerm (univ i) e vw (ctxLength Δ)
    in b , quoteNfConv (quoteCong refl refl l′ l) h , eq

  moveReturn : ∀ {p q T W j Γ b x y} →
    (∀ {a D} → GluedTm p T Γ a D x → GluedTm q W Γ a D y) →
    Delivered p T j Γ b (VRet x) → Delivered q W j Γ b (VRet y)
  moveReturn f (yielded eq a) = yielded eq (f a)

TypeRespect : ℕ → Set
TypeRespect m = ∀ {i j s} {T : Dom s} {T′ W′ W′′ Γ A} →
  (p : T ~ W′ ∈ᵣ Code i) (e : T ~ T′ ∈ᵣ Code m) (q : T′ ~ W′′ ∈ᵣ Code j) → RealTy p Γ A → RealTy q Γ A

module Respect (m : ℕ) (smaller : ∀ {l} → l <′ m → TypeRespect l) where

  ty : TypeRespect m
  tm : ∀ {i s} {T : Dom s} {W′ T′ j W′′ v w Γ a A} →
    (p : T ~ W′ ∈ᵣ Code i) (e : T ~ T′ ∈ᵣ Code m) (q : T′ ~ W′′ ∈ᵣ Code j) →
    v ~ w ∈ᵣ El e → RealTm p Γ a A v → RealTm q Γ a A w

  ty′ : ∀ {s} {T : Dom s} {S S′ T′ i W′ j W′′ Γ A} → T ≡ S → S′ ≡ T′ →
    (p : T ~ W′ ∈ᵣ Code i) (e : S ~ S′ ∈ᵣ Code m) (q : T′ ~ W′′ ∈ᵣ Code j) → RealTy p Γ A → RealTy q Γ A
  ty′ refl refl = ty

  tm′ : ∀ {s} {T : Dom s} {S S′ T′ v x i W′ j W′′ w Γ a A} → T ≡ S → S′ ≡ T′ → v ≡ x →
    (p : T ~ W′ ∈ᵣ Code i) (e : S ~ S′ ∈ᵣ Code m) (q : T′ ~ W′′ ∈ᵣ Code j) →
    x ~ w ∈ᵣ El e → RealTm p Γ a A v → RealTm q Γ a A w
  tm′ refl refl refl = tm

  ty (PERF _) e@(PERF _) (PERF _) t =
    glueTy (formed t) (moveType e (quoteType t)) tt
  ty PERUnivNat PERUnivNat PERUnivNat t = t
  ty PERUnivSig₀ PERUnivSig₀ PERUnivSig₀ t = t
  ty (PERUnivSig₁ p) e₀@(PERUnivSig₁ e) (PERUnivSig₁ q) t =
    glueTy (formed t) (moveType e₀ (quoteType t)) λ r → let D , view , d = typeData t r
      in D , view , ty p e q d
  ty (PERUnivId _ _ _ _) e@(PERUnivId _ _ _ _) (PERUnivId _ _ _ _) t =
    glueTy (formed t) (moveType e (quoteType t)) tt
  ty (PERUnivLift p) e₀@(PERUnivLift e) (PERUnivLift q) t =
    glueTy (formed t) (moveType e₀ (quoteType t)) λ r → let D , view , d = typeData t r
      in D , view , ty p e q d
  ty (PERU p) e₀@(PERU e) (PERU q) t =
    glueTy (formed t) (moveType e₀ (quoteType t)) λ r → let D , view , d = typeData t r
      in D , view , ty p e q d
  ty (PERUnivSigma p f) e₀@(PERUnivSigma e g) (PERUnivSigma q h) t =
    glueTy (formed t) (moveType e₀ (quoteType t)) λ r → let
        D , C , view , d , c = typeData t r
      in D , C , view , ty p e q d , λ s arg a → let
        rev = UnivProperties.symTy (univ m) e
        rr = coherentₗ q rev arg
        ee = UnivProperties.unflipEl (univ m) e rr
        pp = coherentₗ e p ee
        l = f pp
        mid = g ee
        h′ = h arg
        -- The codomain c expects an argument realized at p. Transport a back
        -- from q along the reversed domain equality before applying c.
        a′ = tm q rev p rr a
      in ty′ (evalClosureCong refl refl (runₗ l) (runₗ mid)) (evalClosureCong refl refl (runᵣ mid) (runₗ h′))
             (result l) (result mid) (result h′) (c s pp a′)
  ty (PERUnivNe p) e@(PERUnivNe _) (PERUnivNe q) t = glueTy (formed t) (moveType e (quoteType t)) tt
  ty (PERUnivUniv p) (PERUnivUniv e) (PERUnivUniv q) t = glueTy (formed t) (quoteType t) tt
  ty (PERUnivPi p f) e₀@(PERUnivPi e g) (PERUnivPi q h) t =
    glueTy (formed t) (moveType e₀ (quoteType t)) λ r → let
        D , C , view , d , c = typeData t r
      in D , C , view , ty p e q d , λ s arg a → let
        rev = UnivProperties.symTy (univ m) e
        rr = coherentₗ q rev arg
        ee = UnivProperties.unflipEl (univ m) e rr
        pp = coherentₗ e p ee
        l = f pp
        mid = g ee
        h′ = h arg
        -- The codomain c expects an argument realized at p. Transport a back
        -- from q along the reversed domain equality before applying c.
        a′ = tm q rev p rr a
      in ty′ (evalClosureCong refl refl (runₗ l) (runₗ mid)) (evalClosureCong refl refl (runᵣ mid) (runₗ h′))
             (result l) (result mid) (result h′) (c s pp a′)

  tm PERUnivNat PERUnivNat PERUnivNat vw t = glueTm (typed t) (gluedType t)
    (moveTerm {i = m} PERUnivNat vw (termReadback t)) (natRealRespect vw (termData t))
  tm PERUnivSig₀ PERUnivSig₀ PERUnivSig₀ vw t = glueTm (typed t) (gluedType t)
    (moveTerm {i = m} PERUnivSig₀ vw (termReadback t)) tt
  tm p₀@(PERUnivSig₁ p) e₀@(PERUnivSig₁ e) q₀@(PERUnivSig₁ q) vw@(_ , y , l , r , h) t =
    glueTm (typed t) (ty p₀ e₀ q₀ (gluedType t)) (moveTerm e₀ vw (termReadback t)) λ s eq → let
        D , _ , view , l′ , d = termData t s eq
      in D , y , view , r , tm′ refl refl (proj₁ (splitCong refl l′ l)) p e q h d
  tm p@(PERUnivId _ _ _ _) e@(PERUnivId _ _ _ _) q@(PERUnivId _ _ _ _) vw t =
    glueTm (typed t) (ty p e q (gluedType t)) (moveTerm e vw (termReadback t)) tt
  tm p₀@(PERUnivLift p) e₀@(PERUnivLift e) q₀@(PERUnivLift q) vw@(PERQuote h) t =
    glueTm (typed t) (ty p₀ e₀ q₀ (gluedType t)) (moveTerm e₀ vw (termReadback t)) λ s eq → let
        D , _ , view , l , d = termData t s eq
      in D , _ , view , ESplice , tm′ refl refl (spliceCong refl l ESplice) p e q h d
  tm p₀@(PERUnivLift p) e₀@(PERUnivLift e) q₀@(PERUnivLift q) vw@(PERLiftNe n h) t =
    glueTm (typed t) (ty p₀ e₀ q₀ (gluedType t)) (moveTerm e₀ vw (termReadback t)) λ s eq → let
        D , _ , view , l , d = termData t s eq
      in D , _ , view , ESpliceN , tm′ refl refl (spliceCong refl l ESpliceN) p e q h d
  tm p₀@(PERU p) e₀@(PERU e) q₀@(PERU q) vw@(related {right = y} l r h) t =
    glueTm (typed t) (ty p₀ e₀ q₀ (gluedType t)) (moveTerm e₀ vw (termReadback t)) λ s eq → let
        D , _ , view , l′ , d = termData t s eq
      in D , y , view , r , tm′ refl refl (forceCong refl l′ l) p e q h d
  tm p₀@(PERF p) e₀@(PERF e) q₀@(PERF q) vw@(blocked n) t =
    glueTm (typed t) (ty p₀ e₀ q₀ (gluedType t)) (moveTerm e₀ vw (termReadback t)) (λ _ _ → pending)
  tm p₀@(PERF p) e₀@(PERF e) q₀@(PERF q) vw@(returns h) t =
    glueTm (typed t) (ty p₀ e₀ q₀ (gluedType t)) (moveTerm e₀ vw (termReadback t)) λ s eq →
      moveReturn (tm p e q h) (termData t s eq)
  tm p₀@(PERUnivSigma p f) e₀@(PERUnivSigma e g) q₀@(PERUnivSigma q j)
     vw@(_ , x , _ , y , l , r , h , k) t =
    glueTm (typed t) (ty p₀ e₀ q₀ (gluedType t)) (moveTerm e₀ vw (termReadback t)) λ s eq → let
        D , C , _ , _ , view , l′ , arg , d , c = termData t s eq
        dx , dy = splitCong refl l′ l
        rev = UnivProperties.symTy (univ m) e
        h′ = coherentₗ rev q (~-left (⟦El⟧ rev) (UnivProperties.flipEl (univ m) e h))
        mid = g h
        L = evalClosureCong refl (cong [_]ₐ dx) (runₗ (f arg)) (runₗ mid)
        R = evalClosureCong refl refl (runᵣ mid) (runₗ (j h′))
      in D , C , x , y , view , r , h′ , tm′ refl refl dx p e q h d ,
         tm′ L R dy (result (f arg)) (result mid) (result (j h′)) k c
  tm p@(PERUnivNe _) e@(PERUnivNe _) q@(PERUnivNe _) vw t = glueTm (typed t) (ty p e q (gluedType t))
    (moveTerm e vw (termReadback t)) tt
  tm p@(PERUnivUniv lt) e@(PERUnivUniv lt′) q@(PERUnivUniv lt″) vw t = let
      cp , real = termData t
      -- Here v and w are themselves types. Their equality lives at the lower
      -- universe level witnessed by lt′, where smaller transports real.
      mid = decodeUniv e vw
      right = UnivProperties.transTy _ (UnivProperties.symTy _ mid) mid
    in glueTm (typed t) (ty p e q (gluedType t)) (moveTerm e vw (termReadback t))
              (right , toLower lt″ right (smaller lt′ cp mid right (fromLower lt cp real)))
  tm p₀@(PERUnivPi p f) e₀@(PERUnivPi e g) q₀@(PERUnivPi q h) vw t =
    glueTm (typed t) (ty p₀ e₀ q₀ (gluedType t)) (moveTerm e₀ vw (termReadback t)) λ r arg view fn a B conv → let
        rev = UnivProperties.symTy (univ m) e
        rr = coherentₗ q rev arg
        ee = UnivProperties.unflipEl (univ m) e rr
        pp = coherentₗ e p ee
        l = f pp
        mid = g ee
        h′ = h arg
        eqₗ = evalClosureCong refl refl (runₗ l) (runₗ mid)
        eqᵣ = evalClosureCong refl refl (runᵣ mid) (runₗ h′)
        B′ = ty′ (≡-sym eqᵣ) (≡-sym eqₗ) (result h′) (UnivProperties.symTy _ (result mid)) (result l) B
        b , app , real = termData t r pp view fn (tm q rev p rr a) B′ conv
        apps = vw ee
      in right apps , runᵣ apps , tm′ eqₗ eqᵣ (appCong refl refl app (runₗ apps))
         (result l) (result mid) (result h′) (result apps) real

private
  lowerRespect : ∀ i {j} → j <′ i → TypeRespect j
  lowerRespect (suc i) <′-base = Respect.ty i (lowerRespect i)
  lowerRespect (suc i) (<′-step lt) = lowerRespect i lt

module Coherent (u : Universe) = Respect (Universe.level u) (lowerRespect (Universe.level u))
