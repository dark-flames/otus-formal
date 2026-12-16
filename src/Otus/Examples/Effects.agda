{-# OPTIONS --without-K --safe #-}
module Otus.Examples.Effects where

open import Otus.Utils
open import Otus.Syntax
open import Otus.Effects
import Otus.Examples.Computation as ComputationExamples
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness using (completenessTy)
open Product
open PropositionalEq
open Empty
open Optional

-- Two names with the same dependent signature. ask takes no arguments
-- and returns one value at the type supplied to the declaration.
D = Uv univ₀
param = tyUniv {s = val} {u = univ₀} CEmp
aType = TmTyConv (TmVarᶻ param) (tyEqUSubst (display param))

ask : Operation (ε ◁ D) (lsuc univ₀)
ask = operation εₜ (Var 0) εₜ (TeleEmpty (ctxExt param))
  (TeleCons (TmCum aType) (TeleEmpty (ctxExt (tyRussel aType))))

S : Signature 2
S _ = declare (lsuc univ₀) (D ▷ εₜ) (TeleCons (TmUniv CEmp) (TeleEmpty (ctxExt param)))
  1 (λ _ → ask)

open Dispatch S

E J′ : EffectId
E = Finite.zero
J′ = Finite.suc Finite.zero

p = idₛ ◀ Sig₀ {𝕞}
q = idₛ ◀ Sig₁ (Sig₀ {𝕞})
tp : ε ⊢ p ⇒ Params E
tp = section param (TmSig₀ CEmp)
tq : ε ⊢ q ⇒ Params E
tq = section param (TmSig₁ (TmSig₀ CEmp))

-- Both instances are well-formed. They cannot inhabit the same row.
-- Conversion of their substitutions would identify two different
-- kernel normal forms, the empty and singleton tuple types.
private
  sameTy : ∀ {A B C D : Val} → ε ⊢ A ≡ⱼ B →
    ε ⊢ A ⇓ᵗʸ C → ε ⊢ B ⇓ᵗʸ D → C ≡ D
  sameTy eq l r with completenessTy eq
  ... | _ , (p , q) , _ = ≡-trans (nbeTyDet l p) (nbeTyDet q r)

  distinct : Sig₀ {𝕞} ≡ Sig₁ Sig₀ → ⊥
  distinct ()

clash : Compatible ε (atom E p) (atom E q) → ⊥
clash c = distinct (sameTy (tyEqSubst₂ (tyRussel aType) tp (c E one one))
    (nbeTy ECEmpty ESEmpty (ETmSubst (ESbExt ESbId ETmSig₀) ETmVarᶻ) RbSig₀)
    (nbeTy ECEmpty ESEmpty
      (ETmSubst (ESbExt ESbId (ETmSig₁ ETmSig₀)) ETmVarᶻ) (RbSig₁ RbSig₀)))

P = atom E p
Q = atom E q
P-ok : Good ε P (lsuc univ₀)
P-ok = singleton {i = E} ≤-refl tp
Q-ok : Good ε Q (lsuc univ₀)
Q-ok = singleton {i = E} ≤-refl tq

-- Repeated declarations of a convertible instance coalesce.
same : Good ε (P ⊔ P) (lsuc univ₀)
same = join P-ok P-ok (unique P-ok)

none : Good ε ∅ (lsuc univ₀)
none = empty CEmp

-- Forward through J′, stop at the inner E(p). Its clause has permission
-- to re-raise E(q) for the outer E(q) in a different row.
inner : Frame ε E p (P ⊔ ∅) Q
inner = handle ≤-refl tp none (λ ()) Q-ok (λ i ())

outer : Frame ε E q (Q ⊔ ∅) ∅
outer = handle ≤-refl tq none (λ ()) none (λ i ())

cross : Frame ε J′ p (atom J′ p ⊔ P) P
cross = handle ≤-refl tp P-ok (λ ()) P-ok (identity P-ok)

rest : Stack ε Q ∅
rest = widen (intoLeft Q-ok) (install outer done)

nested : Stack ε P ∅
nested = widen (intoRight P-ok)
  (install cross (widen (intoLeft P-ok) (install inner rest)))

stop : lookup E nested ≡ just p
stop = refl

rethrow : lookup E rest ≡ just q
rethrow = refl

response = At.Result E Finite.zero p εᵣ

typed : ε ⊢ response
typed = At.resultType E Finite.zero tp (nil CEmp)

resumeAtSameType : ε ⊢ response ≡ⱼ response
resumeAtSameType = proj₂ (selected {i = E} Finite.zero tp (nil CEmp) nested stop)

-- Widen the request row for ask(A) by an unrelated name. The handler
-- uses a convertible representative of A. The response is F A even
-- when A itself is a function, so the caller still needs a let.
module FunctionResponse where
  module C = ComputationExamples.FunctionResult

  a = idₛ ◀ C.A
  b = idₛ ◀ (C.A [ idₛ ]ₑ)
  extra = atom J′ p

  ta : ε ⊢ a ⇒ Params E
  ta = section param (C.function CEmp)

  ab : ε ⊢ a ≡ⱼ b ⇒ Params E
  ab = sectionEq param (TmEqSym (TmEqSubstId (C.function CEmp)))

  extended : Covers ε (atom E a) (atom E b ⊔ extra)
  extended Finite.zero one = b , lhs one , ab
  extended (Finite.suc Finite.zero) ()

  handler : Frame ε E b (atom E b ⊔ extra) extra
  handler = let
      extraOK = singleton {i = J′} ≤-refl tp
    in handle ≤-refl (proj₂ (sbEqWf ab)) extraOK (λ ()) extraOK (identity extraOK)

  path : Stack ε (atom E a) extra
  path = widen extended (install handler done)

  result : ε ⊢ At.Result E Finite.zero b εᵣ ≡ⱼ C.P
  result = let
      match = proj₂ (selected {i = E} Finite.zero ta (nil CEmp) path refl)
      arg = tyEqRussel (TmEqConv (TmEqSubstVarExt aType ta) (tyEqUSubst ta))
      request = tyEqTrans (tyEqFreeSubst (tyRussel aType) ta) (tyEqFree arg)
    in tyEqTrans (tyEqSym match) request
