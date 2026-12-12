{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Rules.Id where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation.Univ
open import Otus.TwoLevel.Semantics.Soundness.Weakening
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Environment
open import Otus.TwoLevel.Semantics.Soundness.Rules.Universe

open Product
open Unit
open GluedTy
open GluedTm
open Realizer
open PropositionalEq

private
  variable
    Γ Δ : Context
    σ : Substitution
    A a b : Obj
    T t v : Object
    u : Universe
    k : ℕ

  -- Refl gets its carrier from the endpoint. No fixed universe for the
  -- readback of that carrier is required in the type judgment.
  reflType : Γ ⊢ a ∷ A → TypeAt Γ A T → NormalAt Γ a A (↓ t ∷ T) →
    TypeAt Γ (Id A a a) (VId T t t)
  reflType Γ⊢a carrier endpoint r = let
      tyJdg _ Γ⊢A = tmWfTy Γ⊢a
      N , rbA , tyEqJdg _ eqA = carrier r
      n , rba , eqa = endpoint r
      push = tyEqRussel (TmEqIdSubst Γ⊢A Γ⊢a Γ⊢a (wkSub r))
    in Id N n n , RbId rbA rba rba , tyEqTrans push (tyEqRussel (TmEqId eqA eqa eqa))

  readCarrier : NormalAt Γ A (Univ u) (↓ T ∷ VUniv u) → Wk Δ k Γ →
    Σ[ N ∈ Obj ] ⌈ T ⌉ᵗʸ (ctxLength Δ) ≡ᵣ N × Δ ⊢ A [ drop k ]ₑ ≡ⱼ N ∈ᵤ u
  readCarrier read r with read r
  ... | N , RbTy rb , eq = N , rb , TmEqConv eq (tyEqUSubst (wkSub r))

  idNormal : Γ ⊢ A ∈ᵤ u → Γ ⊢ a ∷ A → Γ ⊢ b ∷ A →
    NormalAt Γ A (Univ u) (↓ T ∷ VUniv u) →
    NormalAt Γ a A (↓ t ∷ T) → NormalAt Γ b A (↓ v ∷ T) →
    NormalAt Γ (Id A a b) (Univ u) (↓ VId T t v ∷ VUniv u)
  idNormal A a b carrier l r wk = let
      N , rbA , eqA = readCarrier carrier wk
      n , rba , eqa = l wk
      m , rbb , eqb = r wk
      push = TmEqIdSubst A a b (wkSub wk)
      eq = TmEqTrans push (TmEqId eqA eqa eqb)
    in Id N n m , RbTy (RbId rbA rba rbb) , tmEqConv' eq (tyEqUSubst (wkSub wk))

  readAsType : NormalAt Γ A (Univ u) (↓ T ∷ VUniv u) → TypeAt Γ A T
  readAsType read wk = let N , rb , eq = readCarrier read wk in N , rb , tyEqRussel eq

idTerm : Γ ⊢ A ∈ᵤ u → Γ ⊢ a ∷ A → Γ ⊢ b ∷ A →
  ValidTerm Γ A (Univ u) → ValidTerm Γ a A → ValidTerm Γ b A → ValidTerm Γ (Id A a b) (Univ u)
idTerm A a b va vl vr env with va env | vl env | vr env
... | instanceTm ETmUniv runA (realizes p _ carrier)
    | instanceTm T runL (realizes q x l)
    | instanceTm W′ runR (realizes r y h)
  with evalCong refl refl runA T | evalCong refl refl runA W′
... | refl | refl = let
    s = envTyped env
    conv = tyEqUSubst s
    dom , _ = universeData p carrier
    code = idCode dom (coherentₗ q dom x) (coherentₗ r dom y)
    As = TmTyConv (typed carrier) conv
    readA = normalEq (tmEqRefl (typed carrier)) conv (termReadback carrier)
    normal = idNormal As (typed l) (typed h) readA (termReadback l) (termReadback h)
    push = TmEqIdSubst A a b s
    ty = glueTy (tySubst (tyRussel (TmId A a b)) s)
         (typeEqAt (tyEqSym (tyEqRussel push)) (readAsType normal)) tt
    norm = normalEq (TmEqSym push) (tyEqSym conv) normal
  in instanceTm ETmUniv (ETmId runA runL runR)
       (inUniverse code ty (TmSubst (TmId A a b) s) conv norm)

reflTerm : Γ ⊢ a ∷ A → ValidTerm Γ a A → ValidTerm Γ Refl (Id A a a)
reflTerm a va env with va env
... | instanceTm T x (realizes dom h t) = let
    s = envTyped env
    tyJdg _ A = tmWfTy a
    code = idCode dom h h
    push = tyEqRussel (TmEqIdSubst A a a s)
    ty = glueTy (tySubst (tyRussel (TmId A a a)) s)
      (typeEqAt (tyEqSym push) (reflType (typed t) (quoteType (gluedType t)) (termReadback t))) tt
    norm = normalEq (TmEqConv (TmEqSym (TmEqReflSubst a s)) push) (tyEqSym push)
      (λ wk → Refl , RbRefl , TmEqReflSubst (typed t) (wkSub wk))
  in instanceTm (ETmId T x x) ETmRefl
       (realizes code (PERRefl h h) (glueTm (TmSubst (TmRefl a) s) ty norm tt))
