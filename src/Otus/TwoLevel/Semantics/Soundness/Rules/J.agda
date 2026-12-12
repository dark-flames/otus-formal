{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Semantics.Soundness.Rules.J where

open import Otus.Utils
open import Otus.TwoLevel.Syntax
import Otus.TwoLevel.Syntax.Typed.Presupposition.Fund as Pres
open import Otus.TwoLevel.Semantics.Normal
open import Otus.TwoLevel.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Relation.Evaluation
open import Otus.TwoLevel.Semantics.Completeness.Validity using (symTypes)
open import Otus.TwoLevel.Semantics.Completeness.Rules.J using (readMotive; reflFiber)
import Otus.TwoLevel.Semantics.Completeness.Fundamental as Model
open import Otus.TwoLevel.Semantics.Soundness.Weakening
open import Otus.TwoLevel.Semantics.Soundness.Relation
open import Otus.TwoLevel.Semantics.Soundness.Reflection
open import Otus.TwoLevel.Semantics.Soundness.Environment
open import Otus.TwoLevel.Semantics.Soundness.Conversion
open import Otus.TwoLevel.Semantics.Soundness.Rules.Universe
open import Otus.TwoLevel.Semantics.Soundness.Rules.Subst
open import Otus.TwoLevel.Semantics.Soundness.Rules.Pi
open import Otus.TwoLevel.Semantics.Soundness.Rules.Id

open Product
open GluedTm
open Realizer
open Related
open PropositionalEq hiding (J)
open Layer using (PERUnivId)

private
  variable
    Γ Δ : Context
    A a b P d p : Obj
    σ : Substitution
    ρ : Env
    T t u V v w D R W′ : Object
    i j : Universe
    n : Neutral obj

  -- Uniform readback at the given world, independent of which
  -- evaluation derivations supplied the semantic term and type.
  readTermAt : TermInstance Δ σ ρ a A → ⟦ A ⟧ ρ ⇝ T → ⟦ a ⟧ ρ ⇝ v →
    Σ[ b ∈ Obj ] ⌈ ↓ v ∷ T ⌉ (ctxLength Δ) ≡ᵣ b × Δ ⊢ a [ σ ]ₑ ≡ⱼ b ∷ A [ σ ]ₑ
  readTermAt (instanceTm A a (realizes _ _ t)) A′ a′
    with evalCong refl refl A A′ | evalCong refl refl a a′
  ... | refl | refl = let
      b , rb , _ = termReadback t (wkId (tmWfCtx (typed t)))
    in b , rb , readAt (typed t) (termReadback t) rb

  readPath : TermInstance Δ σ ρ p (Id A a b) → ⟦ p ⟧ ρ ⇝ ↑ n ∷ W′ →
    Σ[ q ∈ Obj ] ⌈ n ⌉ⁿ (ctxLength Δ) ≡ᵣ q × Δ ⊢ p [ σ ]ₑ ≡ⱼ q ∷ Id A a b [ σ ]ₑ
  readPath tm@(instanceTm I@(ETmId _ _ _) _ _) run with readTermAt tm I run
  ... | q , RbNId rb , eq = q , rb , eq

  -- Gluing for the result type follows by ordinary dependent application.
  -- The second binder is specialized by motiveAt before applying the path.
  validResult : Γ ⊢ A ∈ᵤ i → Γ ⊢ a ∷ A → Γ ⊢ b ∷ A → Γ ⊢ P ∷ Motive A a j →
    Γ ⊢ p ∷ Id A a b → ValidTerm Γ A (Univ i) → ValidTerm Γ a A → ValidTerm Γ b A →
    ValidTerm Γ P (Motive A a j) → ValidTerm Γ p (Id A a b) → ValidType Γ (P ∙[ object ] b ∙[ object ] p)
  validResult {Γ} {A} {i} {a} {j = j} carrier x y fn path vA vx vy vf vp = let
      D = tyRussel carrier
      g = display D
      wk : ValidSub (Γ ◁ A) (drop 1) Γ
      wk = subDrop (SbId (tyWfCtx D)) D subId
      A↑ = TmTyConv (TmSubst carrier g) (tyEqUSubst g)
      vA↑ = convertTerm (tyEqUSubst g) (termSub carrier g vA wk)
      I = tyPaths carrier x
      vI = idTerm A↑ (TmSubst x g) (TmVarᶻ D) vA↑ (termSub x g vx wk) (varZero D)
      body = decode (piTerm I (TmUniv (ctxExt (tyRussel I))) vI (universeTerm j))
      f = convertTerm (motiveAt carrier x y) (appTerm fn y body vf vy)
      result = appTerm (motiveApp carrier x y fn) path (decode (universeTerm j)) f vp
      s = section (tyRussel (TmId carrier x y)) path
    in decode (convertTerm (tyEqUSubst s) result)

  -- Rewriting both the endpoint and the proof brings the expression
  -- into the precise syntactic shape required by the β rule.
  contract : Γ ⊢ A ∈ᵤ i → Γ ⊢ a ∷ A → Γ ⊢ b ∷ A → Γ ⊢ P ∷ Motive A a j →
    Γ ⊢ d ∷ P ∙[ object ] a ∙[ object ] Refl → Γ ⊢ p ∷ Id A a b → Δ ⊢ σ ⇒ Γ →
    Δ ⊢ b [ σ ]ₑ ≡ⱼ a [ σ ]ₑ ∷ A [ σ ]ₑ →
    Δ ⊢ p [ σ ]ₑ ≡ⱼ Refl ∷ Id A a b [ σ ]ₑ →
    (Δ ⊢ J A a b P d p [ σ ]ₑ ≡ⱼ d [ σ ]ₑ ∷ (P ∙[ object ] b ∙[ object ] p) [ σ ]ₑ) ×
    (Δ ⊢ (P ∙[ object ] b ∙[ object ] p) [ σ ]ₑ ≡ⱼ (P ∙[ object ] a ∙[ object ] Refl) [ σ ]ₑ)
  contract A a b P d p s b≡a p≡r = let
      A′ , a′ , b′ , P′ , d′ , p′ = jSubstArgs A a b P d p s
      path = TmEqConv p≡r (tyEqRussel (TmEqIdSubst A a b s))
      change = TmEqJ (tmEqRefl A′) (tmEqRefl a′) b≡a (tmEqRefl P′) (tmEqRefl d′) path
      fiber = tyEqRussel (motiveResultEq A′ a′ b′ p′ (tmEqRefl P′) b≡a path)
      beta = tmEqConv' (TmEqIdBeta A′ a′ P′ d′) fiber
      push = TmEqJSubst (TmJ A a b P d p) s
      target = tyEqRussel (motiveResultSubst A a b P p s)
      base = tyEqRussel (motiveBaseSubst A a P s)
    in TmEqTrans push (tmEqConv' (TmEqTrans change beta) target) ,
       tyEqTrans target (tyEqTrans fiber (tyEqSym base))

  -- Coherence moves the base value into the semantic result fiber.
  -- This step is essential when the two equal endpoints evaluate to
  -- different values, e.g. a neutral function and its η-expansion.
  baseAtResult : Γ ⊢ P ∷ Motive A a j → Γ ⊢ p ∷ Id A a b → GluedEnv Δ Γ σ ρ →
    ⟦ p ⟧ ρ ⇝ VRefl → ⟦ P ∙[ object ] a ∙[ object ] Refl ⟧ ρ ⇝ D → ⟦ P ∙[ object ] b ∙[ object ] p ⟧ ρ ⇝ R →
    Realizer Δ (d [ σ ]ₑ) ((P ∙[ object ] a ∙[ object ] Refl) [ σ ]ₑ) w D →
    Realizer Δ (d [ σ ]ₑ) ((P ∙[ object ] a ∙[ object ] Refl) [ σ ]ₑ) w R
  baseAtResult P p env r D R z
    with symTypes (reflFiber (proj₂ (Model.validTerm (Pres.tmFund P)) (envMember env))
                             (proj₂ (Model.validTerm (Pres.tmFund p)) (envMember env)) r)
  ... | related l h e with evalCong refl refl l D | evalCong refl refl h R
  ... | refl | refl = transportReal e (coherentₗ (code z) e (member z)) z

  -- Establish self-relatedness at every depth, as required by reflection.
  frameNe : ∀ {k A′ B′} {h : VId T t u ~ VId T t u ∈ ⟦Univ⟧ k} →
    ⟦ A ⟧ ρ ⇝ T → ⟦ a ⟧ ρ ⇝ t → ⟦ Motive A a j ⟧ ρ ⇝ V →
    Realizer Δ P A′ v V → Realizer Δ d B′ w D → n ~ n ∈ Ne →
    NJ (VId T t u) v (↓ w ∷ D) n ~ NJ (VId T t u) v (↓ w ∷ D) n ∈ Ne
  frameNe {k = k} {h = h} A a M (realizes {l} F f _) (realizes {m} B z _) ne x
    with Readback.readType k h x
  ... | _ , I@(RbId _ _ _) , _ = let
      P , r , _ = Readback.readTerm l F f x
      d , s , _ = Readback.readTerm m B z x
      p , t , _ = ne x
      rb = RbNJ I (readMotive M A a r) s t
    in J _ _ _ P d p , rb , rb

module PathInduction {Γ : Context} {A a b P d p : Obj} {i j : Universe}
  (carrier : Γ ⊢ A ∈ᵤ i) (x : Γ ⊢ a ∷ A) (y : Γ ⊢ b ∷ A) (fn : Γ ⊢ P ∷ Motive A a j)
  (base : Γ ⊢ d ∷ P ∙[ object ] a ∙[ object ] Refl) (path : Γ ⊢ p ∷ Id A a b)
  (vA : ValidTerm Γ A (Univ i)) (vx : ValidTerm Γ a A) (vy : ValidTerm Γ b A)
  (vf : ValidTerm Γ P (Motive A a j)) (vd : ValidTerm Γ d (P ∙[ object ] a ∙[ object ] Refl))
  (vp : ValidTerm Γ p (Id A a b)) where

  private
    elim = TmJ carrier x y fn base path
    target = tyRussel (motiveResult carrier x y fn path)

  -- Read the frame in each weakened environment. The annotations, P,
  -- d and the path are first read at their substituted types. Moving
  -- the substitution through the motive then makes J congruence apply.
  neutral : GluedEnv Δ Γ σ ρ → ⟦ A ⟧ ρ ⇝ T → ⟦ a ⟧ ρ ⇝ t → ⟦ b ⟧ ρ ⇝ u →
    ⟦ Motive A a j ⟧ ρ ⇝ V → ⟦ P ⟧ ρ ⇝ v → ⟦ P ∙[ object ] a ∙[ object ] Refl ⟧ ρ ⇝ D →
    ⟦ d ⟧ ρ ⇝ w → ⟦ p ⟧ ρ ⇝ ↑ n ∷ W′ →
    NeutralAt Δ (J A a b P d p [ σ ]ₑ) ((P ∙[ object ] b ∙[ object ] p) [ σ ]ₑ) (NJ (VId T t u) v (↓ w ∷ D) n)
  neutral env T x′ y′ M F D z proof wk = let
      tail = envWeak env wk
      g = envTyped tail
      N , rA , eqA = readUniverse tail (vA tail) T
      l , rx , eqx = readTermAt (vx tail) T x′
      r , ry , eqy = readTermAt (vy tail) T y′
      Q , rf , eqf = readTermAt (vf tail) M F
      c , rd , eqd = readTermAt (vd tail) D z
      q , rp , eqp = readPath (vp tail) proof
      motive = TmEqConv eqf (motiveSubst carrier x g)
      baseEq = TmEqConv eqd (tyEqRussel (motiveBaseSubst carrier x fn g))
      pathEq = TmEqConv eqp (tyEqRussel (TmEqIdSubst carrier x y g))
      congr = TmEqJ eqA eqx eqy motive baseEq pathEq
      conv = tyEqRussel (motiveResultSubst carrier x y fn path g)
      push = TmEqTrans (TmEqJSubst elim g) (tmEqConv' congr conv)
      assoc = TmEqSubstSubst elim (envTyped env) (wkSub wk)
      eq = tmEqConv' (TmEqTrans assoc push) (tyEqSubstSubst target (envTyped env) (wkSub wk))
    in J N l r Q c q , RbNJ (RbId rA rx ry) (readMotive M T x′ rf) rd rp , eq

  realize : GluedEnv Δ Γ σ ρ → TermInstance Δ σ ρ p (Id A a b) →
    TermInstance Δ σ ρ P (Motive A a j) → TermInstance Δ σ ρ d (P ∙[ object ] a ∙[ object ] Refl) →
    TypeInstance Δ σ ρ (P ∙[ object ] b ∙[ object ] p) → TermInstance Δ σ ρ (J A a b P d p) (P ∙[ object ] b ∙[ object ] p)
  realize {Δ} env (instanceTm (ETmId T a′ b′) proof (realizes {k} (PERUnivId dom _ _ _) (PERRefl a~b _) t))
          (instanceTm M F f) (instanceTm D z baseVal) (instanceTy R _ _) = let
      left = instanceRealAt (vx env) a′ T dom
      right = instanceRealAt (vy env) b′ T dom
      _ , ra , rb = Readback.readTerm k dom a~b (ctxLength Δ)
      a≡N = readAt (typed left) (termReadback left) ra
      b≡N = readAt (typed right) (termReadback right) rb
      b≡a = TmEqTrans b≡N (TmEqSym a≡N)
      p≡r = readAt (typed t) (termReadback t) RbRefl
      eq , conv = contract carrier x y fn base path (envTyped env) b≡a p≡r
      value = baseAtResult fn path env proof D R baseVal
      real = changeReal (TmEqConv (TmEqSym eq) conv) (tyEqSym conv) value
    in instanceTm R (ETmJRefl F z proof) real
  realize env (instanceTm I@(ETmId T a′ b′) proof (realizes h@(PERUnivId _ _ _ _) (PERIdNe n~n) _))
          (instanceTm M F f) (instanceTm D z baseVal) (instanceTy {level = l} R codeR realR) = let
      ne = frameNe {h = h} T a′ M f baseVal n~n
      read = neutral env T a′ b′ M F D z proof
      real = reflect codeR ne (TmSubst elim (envTyped env)) realR read
    in instanceTm R (ETmJN F z proof I D R) (realizes codeR (Readback.reflectNe l codeR ne) real)

  term : ValidTerm Γ (J A a b P d p) (P ∙[ object ] b ∙[ object ] p)
  term env = realize env (vp env) (vf env) (vd env)
    (validResult carrier x y fn path vA vx vy vf vp env)
