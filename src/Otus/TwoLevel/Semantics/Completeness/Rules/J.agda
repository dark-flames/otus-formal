{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Completeness.Rules.J where

open import Otus.Utils
open import Otus.TwoLevel.Syntax.Untyped
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Completeness.Validity
open import Otus.TwoLevel.Semantics.Completeness.Rules.Subst
open import Otus.TwoLevel.Semantics.Completeness.Rules.Pi
open import Otus.TwoLevel.Semantics.Completeness.Rules.Id

open Product
open PropositionalEq hiding (J)
open Related
open Layer using (PERUnivPi; PERUnivId)

private
  variable
    Γ Δ : Context
    A B a a′ b b′ P Q d d′ p q C : Obj
    γ : Substitution
    ρ θ : Env
    T W′ v t : Object
    i j k l m : Universe
    n : ℕ

  self : Γ ⊨ a ≡ b ∷ A → Γ ⊨ a ≡ a ∷ A
  self t = validTrans t (validSym t)

  motiveTypes : Γ ⊨ A ≡ B ∷ Univ i → Γ ⊨ a ≡ a′ ∷ A →
    Γ ⊨ Motive A a j ≡ Motive B a′ j ∷ Univ (i ⊔ᵤ (i ⊔ᵤ lsuc j))
  motiveTypes {Γ} {D} {E} {i} {j = j} A a = let
      dom : Γ ⊨ D ≡ D
      dom = i , λ e → asTypes (proj₂ (self A) e)
      push : Γ ◁ D ⊨ D [ drop 1 ]ₑ ≡ E [ drop 1 ]ₑ ∷ Univ i
      push = lsuc i , λ { (PEREnvExt e _ _) →
        asTerms (underSb (ESbDropₛ ESbId) (ESbDropₛ ESbId) (asTypes (proj₂ A e))) }
      I = validId push (tmSubst a (sbDrop sbId)) (validVarZero dom)
    in validPi A (validPi I (lsuc (lsuc j) , λ _ → asTerms (univTypes j)))

-- Readback of a motive is precisely readback at its two nested Π types.
-- Matching their closures identifies the fresh path's carrier and base.
readMotive : ⟦ Motive A a j ⟧ ρ ⇝ W′ → ⟦ A ⟧ ρ ⇝ T → ⟦ a ⟧ ρ ⇝ t →
  ⌈ ↓ v ∷ W′ ⌉ n ≡ᵣ P → ReadMotive T t v n P
readMotive (ETmPi A _) A′ a′
  (RbLam f (EClosure₁ (ETmPi (ETmId (ETmSubst (ESbDropₛ ESbId) D)
                                    (ETmSubst (ESbDropₛ ESbId) a) ETmVarᶻ) _))
           (RbLam g (EClosure₁ ETmUniv) (RbTy r)))
  with evalCong refl refl A A′ | evalCong refl refl D A′ | evalCong refl refl a a′
... | refl | refl | refl = RbMotive f g r

-- Applying related motives to related endpoints and proofs yields
-- related types at j, independently of the level of the carrier.
applyMotive : ρ ∣ θ ⊨[ k ] P ≡ Q ∷ Motive A a j →
  ρ ∣ θ ⊨[ l ] b ≡ b′ ∷ A → ρ ∣ θ ⊨[ m ] p ≡ q ∷ Id A a b →
  ρ ∣ θ ⊨[ j ] P ∙[ object ] b ∙[ object ] p ≡ Q ∙[ object ] b′ ∙[ object ] q
applyMotive (atType (related (ETmPi A _) (ETmPi B _) (PERUnivPi dom cod)) (related P Q f))
            (atType D (related b b′ h)) (atType I (related p q r))
  with retypeₗ D (related A B dom) h
... | arg with cod arg | f arg
... | related (EClosure₁ (ETmPi (ETmId (ETmSubst (ESbDropₛ ESbId) T)
                                      (ETmSubst (ESbDropₛ ESbId) x) ETmVarᶻ) _))
              (EClosure₁ (ETmPi _ _)) (PERUnivPi paths′ fiber)
    | related l r′ fn
  with coherentₗ′ (evalCong refl refl (runₗ I) (ETmId T x b)) (result I) paths′ r
... | path with fiber path | fn path
... | related (EClosure₁ ETmUniv) (EClosure₁ ETmUniv) univEq | related s t eq =
  related (ETmApp (ETmApp P b l) p s) (ETmApp (ETmApp Q b′ r′) q t) (decodeUniv univEq eq)

-- A computation at Refl must transport the base case along the motive.
-- The endpoint relation comes from PERRefl, never from a neutral proof.
reflFiber : ρ ∣ θ ⊨[ k ] P ≡ P ∷ Motive A a j →
  ρ ∣ θ ⊨[ l ] p ≡ q ∷ Id A a b → ⟦ p ⟧ ρ ⇝ VRefl →
  ρ ∣ θ ⊨[ j ] P ∙[ object ] b ∙[ object ] p ≡ P ∙[ object ] a ∙[ object ] Refl
reflFiber P (atType I@(related (ETmId A x y) (ETmId A′ x′ y′) (PERUnivId dom _ x~x′ y~y′))
                    (related run _ h)) r with evalCong refl refl run r
... | refl with h
... | PERRefl x~y x′~y′ = let
    R = ⟦El⟧ dom
    y~x′ = ~-trans R (~-sym R x~y) x~x′
    arg = atType (related A A′ dom) (related y x′ y~x′)
    path = atType I (related r ETmRefl (PERRefl x~y x′~y′))
  in applyMotive P arg path

private
  -- The right annotations may be convertible to the left annotations.
  -- Read P and d at their respective motive and base types on each side.
  frame : ∀ {e e′} →
    (I : ρ ∣ θ ⊨[ i ] Id A a b ≡ Id B a′ b′) →
    ρ ∣ θ ⊨[ l ] Motive A a j ≡ Motive B a′ j →
    (F : ρ ∣ θ ⊨[ k ] P ≡ Q ∷ Motive A a j) →
    (D : ρ ∣ θ ⊨[ j ] P ∙[ object ] a ∙[ object ] Refl ≡ Q ∙[ object ] a′ ∙[ object ] Refl) →
    (z : ρ ∣ θ ⊨[ m ] d ≡ d′ ∷ P ∙[ object ] a ∙[ object ] Refl) → e ~ e′ ∈ Ne →
    NJ (left I) (left (terms F)) (↓ left (terms z) ∷ left D) e ~
    NJ (right I) (right (terms F)) (↓ right (terms z) ∷ right D) e′ ∈ Ne
  frame {i = i} {l = l} {j = j} I@(related (ETmId A x y) (ETmId B x′ y′) h) M F D z n k
    with Readback.readType i h k
  ... | _ , lI@(RbId _ _ _) , rI = let
      readFn = Readback.readTerm l (result M) (retypeₗ (types F) M (result (terms F)))
      readBase = Readback.readTerm j (result D) (retypeₗ (types z) D (result (terms z)))
      P , lP , rP = readFn k
      d , ld , rd = readBase k
      p , lp , rp = n k
    in J _ _ _ P d p , RbNJ lI (readMotive (runₗ M) A x lP) ld lp ,
                       RbNJ rI (readMotive (runᵣ M) B x′ rP) rd rp

validJ : Γ ⊨ A ≡ B ∷ Univ i → Γ ⊨ a ≡ a′ ∷ A → Γ ⊨ b ≡ b′ ∷ A →
  Γ ⊨ P ≡ Q ∷ Motive A a j → Γ ⊨ d ≡ d′ ∷ P ∙[ object ] a ∙[ object ] Refl → Γ ⊨ p ≡ q ∷ Id A a b →
  Γ ⊨ J A a b P d p ≡ J B a′ b′ Q d′ q ∷ P ∙[ object ] b ∙[ object ] p
validJ {Γ} {A} {B} {i} {a} {a′} {b} {b′} {P} {Q} {j} {d} {d′} {p} {q} AB aa′ bb′ PQ dd′ pq = j , proof
  where
    target : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ → ρ ∣ θ ⊨[ j ] P ∙[ object ] b ∙[ object ] p ≡ P ∙[ object ] b ∙[ object ] p
    target e = applyMotive (proj₂ (self PQ) e) (proj₂ (self bb′) e) (proj₂ (self pq) e)

    proof : ∀ {ρ θ} → ρ ~ θ ∈ ⟦Ctx⟧ Γ →
      ρ ∣ θ ⊨[ j ] J A a b P d p ≡ J B a′ b′ Q d′ q ∷ P ∙[ object ] b ∙[ object ] p
    proof e with proj₂ pq e | proj₂ PQ e | proj₂ dd′ e
    ... | path@(atType (related (ETmId _ _ _) (ETmId _ _ _) (PERUnivId _ _ _ _))
                        (related l r (PERRefl _ _))) | F | atType D z = let
        R = target e
        R~D = reflFiber (proj₂ (self PQ) e) path l
        eq = retypeₗ R~D R (retypeᵣ D R~D (result z))
      in atType R (related (ETmJRefl (runₗ (terms F)) (runₗ z) l)
                           (ETmJRefl (runᵣ (terms F)) (runᵣ z) r) eq)
    ... | path@(atType (related (ETmId _ _ _) (ETmId _ _ _) (PERUnivId _ _ _ _))
                        (related l r (PERIdNe n))) | F | z = let
        I = asTypes (proj₂ (validId AB aa′ bb′) e)
        M = asTypes (proj₂ (motiveTypes {j = j} AB aa′) e)
        D = applyMotive F (proj₂ aa′ e) (proj₂ (validRefl (self aa′)) e)
        R = applyMotive F (proj₂ bb′ e) path
        ne = frame I M F D z n
        h = Readback.reflectNe j (result R) ne
        L = ETmJN (runₗ (terms F)) (runₗ (terms z)) l (runₗ I) (runₗ D) (runₗ R)
        H = ETmJN (runᵣ (terms F)) (runᵣ (terms z)) r (runᵣ I) (runᵣ D) (runᵣ R)
      in atType (target e) (related L H (retypeₗ R (target e) h))

jBeta : Γ ⊨ A ≡ A ∷ Univ i → Γ ⊨ a ≡ a ∷ A →
  Γ ⊨ P ≡ P ∷ Motive A a j → Γ ⊨ d ≡ d ∷ P ∙[ object ] a ∙[ object ] Refl →
  Γ ⊨ J A a a P d Refl ≡ d ∷ P ∙[ object ] a ∙[ object ] Refl
jBeta A a P (u , d) = u , λ e → let
    atType D z = d e
    F = terms (proj₂ P e)
  in atType D (related (ETmJRefl (runₗ F) (runₗ z) ETmRefl) (runᵣ z) (result z))

jSubst : Δ ⊨ J A a b P d p ≡ J A a b P d p ∷ C → Γ ⊨ γ ≡ γ ⇒ Δ →
  Γ ⊨ J A a b P d p [ γ ]ₑ ≡
    J (A [ γ ]ₑ) (a [ γ ]ₑ) (b [ γ ]ₑ) (P [ γ ]ₑ) (d [ γ ]ₑ) (p [ γ ]ₑ) ∷ C [ γ ]ₑ
jSubst t g = mapRight push (tmSubst t g)
  where
    push : ∀ {A a b P d p ρ γ v} → ⟦ J A a b P d p [ γ ]ₑ ⟧ ρ ⇝ v →
      ⟦ J (A [ γ ]ₑ) (a [ γ ]ₑ) (b [ γ ]ₑ) (P [ γ ]ₑ) (d [ γ ]ₑ) (p [ γ ]ₑ) ⟧ ρ ⇝ v
    push (ETmSubst s (ETmJRefl P d p)) = ETmJRefl (ETmSubst s P) (ETmSubst s d) (ETmSubst s p)
    push (ETmSubst s (ETmJN P d p (ETmId A x y) (ETmApp (ETmApp F a l) ETmRefl r)
                                                 (ETmApp (ETmApp G b l′) q r′))) =
      ETmJN (ETmSubst s P) (ETmSubst s d) (ETmSubst s p)
            (ETmId (ETmSubst s A) (ETmSubst s x) (ETmSubst s y))
            (ETmApp (ETmApp (ETmSubst s F) (ETmSubst s a) l) ETmRefl r)
            (ETmApp (ETmApp (ETmSubst s G) (ETmSubst s b) l′) (ETmSubst s q) r′)
