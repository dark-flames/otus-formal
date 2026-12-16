# otus-formal

Otus is a two-level dependent type theory formalized in Agda. The inner
language is intensional Martin-Löf type theory (MLTT). The outer language
uses call-by-push-value (CBPV) to distinguish values from computations.
Both stages use **one [term family](src/Otus/Syntax/Untyped/Term.agda)**,
one [context](src/Otus/Syntax/Untyped/Context.agda) and one normalization
theorem. Two well-typed terms at the same type in the same context are
judgmentally equal exactly when their normal forms coincide.

These results concern the annotated kernel. Type information on `J`,
`Bind` and `Splice` supports readback. Recovering it from surface syntax and
comparing semantic values directly in a compiler are separate problems.

## Check the proofs

Use [Agda 2.9.0](https://github.com/agda/agda/releases/tag/v2.9.0) and the
[Agda standard library 2.4.1](https://github.com/agda/agda-stdlib/releases/tag/v2.4.1).
Add the absolute path to `standard-library.agda-lib` to the `libraries` file
in the directory printed by `agda --print-agda-app-dir`. From the repository
root, run both checks with the `--safe --without-K` flags supplied by
[otus.agda-lib](otus.agda-lib).

```sh
make                  # Check the public API through src/Entry.agda
agda --build-library  # Also check the examples and all other modules
```

## One syntax, two stages

[Entry](src/Entry.agda) exposes [Syntax](src/Otus/Syntax.agda) and
[Semantics](src/Otus/Semantics.agda). [Computation](src/Otus/Computation.agda)
and [Bridge](src/Otus/Bridge.agda) derive telescope-level operations and
their laws in the same [typing and equality judgments](src/Otus/Syntax/Typed/Base.agda).

| Stage | Terms and types | May bind a variable | Selected kernel forms |
| --- | --- | --- | --- |
| Object | `Obj = Tm obj` | Yes | `Pi object`, `Id`, `Refl`, `J`, `Nat`, `NatElim`, `Splice` |
| Meta | `Val = Tm val` | Yes | `Pi meta`, `U`, `Thunk`, `LiftT`, `Quote` |
| Meta | `Comp = Tm cmp` | No | `Force`, `Free`, `Ret`, `Bind` |

All three sorts have cumulative predicative universes. A single de Bruijn
index counts both kinds of binder. Explicit substitutions and the
[evaluation environment](src/Otus/Semantics/Normal/Domain.agda) extend with
object terms or meta values.

`Pi`, `Lam` and application are unary and have judgmental β and η.
Object functions map objects to objects. Meta functions map values to
values. For a computation body `t : X`, the function `λx. thunk t` has
type `Πᵛ(x : A). U X`. Call it with `force (f a)`. A producer of a
function of type `P` has type `F P εₜ`. Use `let f ← producer in force (f a)`.
[`Syntax.Curried`](src/Otus/Syntax/Typed/Function.agda) derives `ObjPi` and
`ValPi` by nesting unary functions.

- [Telescopes](src/Otus/Syntax/Typed/Telescope.agda) may be empty. Exactly
  the nonempty tuples have η. With `n` fields and zero-based indices,
  `Proj r k` requires `k + 1 ≤ n`. The slice `Tail r k` skips through field
  `k` and requires `k + 3 ≤ n`, leaving at least two fields. The
  [typing rules](src/Otus/Syntax/Typed/Tuple.agda) prove sufficiency.
  [Readback and determinism](src/Otus/Semantics/Telescope.agda) prove
  necessity at both stages, including after conversion. The kernel expands
  the outer pair of the suffix by η. For every legal slice, `TailDrop`
  proves it judgmentally equal to the chain of second projections.
- [Identity types](src/Otus/Examples/Identity.agda) retain the carrier in
  `Id A a b` and the path type in `J A a b P d p` for type-directed readback.
  Both forms are saturated. Only `Refl` triggers β. A neutral loop has no
  judgmental η. This leaves the derivability of propositional K or UIP open.
  The motive universe is independent of the carrier universe.
  Natural numbers model an inductive type at the object stage.
- `F A Θ` returns the nonempty telescope `A ▷ Θ`. Arity distinguishes
  multiple results from a single tuple. `LetBeta` substitutes all returned
  fields together. The kernel represents a let body by a value continuation
  `Cont A X = Pi meta A (U (X [ drop 1 ]ₑ))`. Consuming `Ret n a` applies
  this continuation to `a` and forces the result. The
  [CBPV examples](src/Otus/Examples/Computation.agda) refute F-η and let
  associativity. They also check an open let in the computation universe.
- `Lift Θ` is a meta value type for code of an entire object record.
  `Splice (Sig Θ) t` consumes a pure computation of type `F (Lift Θ) εₜ`.
  It expects one code result even for an empty record. A generator can
  therefore run on a quoted variable inside an object lambda. The
  [staging examples](src/Otus/Examples.agda) check this with an open
  generator and again after substituting the identity generator.
  `SpliceVal` wraps a code value in `Return` and `SpliceThunk` uses `Force`.
  The normalization theorem covers the pure kernel.

## Global effect dispatch

[`Effects`](src/Otus/Effects.agda) checks the static dispatch rules separately
from the pure normalization theorem. A [finite signature](src/Otus/Effects/Signature.agda)
gives each effect a closed parameter telescope. Parameters are kernel
substitutions. Operation arguments and nonempty result telescopes can
depend on them.

[Rows](src/Otus/Effects/Rows.agda) retain every occurrence of each key.
A checked join requires convertible records on overlaps. A common
well-formed upper bound implies compatibility. [Dispatch](src/Otus/Effects/Dispatch.agda)
searches the active frames by name alone. `nearest` shows that a matched
request has the handler's parameters up to conversion, or that the
request is covered by the output row. `selected` transports its arguments
and result type. `lookupSub` proves that substitution preserves the choice.
The [examples](src/Otus/Examples/Effects.agda) include a rejected overlap,
forwarding, rethrowing the same name at a different instance and widening
a request whose response contains a function.

This proof concerns effect rows and the active stack. Evaluation and
normalization of effectful terms, including resuming a continuation,
remain separate work.

## Normalization by evaluation

The [normalization judgments](src/Otus/Semantics/Normal/Normalization.agda)
cover terms and types at every sort. [Evaluation](src/Otus/Semantics/Normal/Eval.agda)
uses de Bruijn levels. [Readback](src/Otus/Semantics/Normal/Quote.agda)
converts them to indices at the current global depth. Each object or
meta binder increments that depth. A quotation passes it through unchanged,
even if a closure captured a shorter environment.

[`readNeutralComp` and `neutralCompUnique`](src/Otus/Semantics/Normal/Properties/Quote.agda)
show that a stuck computation keeps its neutral spine at every type where
readback succeeds. For a producer of a function, η expands the function
inside a return. There is no Π at the computation sort.

`Splice A (Ret 0 (Quote r))` computes to `r`. The two stuck cases retain
the target `A` and the producer. Readback preserves the `Ret` around a
neutral code value or the full spine of a neutral computation, including
any pending `Bind`. Neither Quote-η nor F-η is needed.

| Property | Proofs |
| --- | --- |
| Typing recovers the context and type | [`tmWfCtx`](src/Otus/Syntax/Typed/Properties/Presupposition.agda), [`tmWfTy`](src/Otus/Syntax/Typed/Properties/Core.agda) |
| Lambda inversion and stability under context equality | [`lamTmInversion`](src/Otus/Syntax/Typed/Properties/Core.agda), [`tmStability`](src/Otus/Syntax/Typed/Properties/Context.agda) |
| Judgmentally equal inputs have a unique common readback | [`completeness` and `completenessTy`](src/Otus/Semantics/Completeness.agda) |
| Each typed input is judgmentally equal to its readback | [`correctness` and `correctnessTy`](src/Otus/Semantics/Soundness.agda) |
| Every typed input has a unique normal form | [`normalization` and `normalizationTy`](src/Otus/Semantics/Normalization.agda) |

For dependent application, follow the diagrams for
[context substitution](src/Otus/Syntax/Typed/Properties/Subst.agda#L243-L253),
[the result type](src/Otus/Syntax/Typed/Properties/Core.agda#L802-L812) and
[semantic application](src/Otus/Semantics/Soundness/Rules/Pi.agda#L197-L209).
The [completeness diagram](src/Otus/Semantics/Completeness/Validity.agda#L152-L161)
and [correctness diagram](src/Otus/Semantics/Soundness/Environment.agda#L171-L181)
show how a common readback relates to the original syntax.

## Extract normal forms

Register `otus.agda-lib` and add `otus` to your project's `depend` field.
The same function extracts normal forms of objects, values and computations.

```agda
open import Entry
open import Otus.Utils
open Product using (proj₁)
open Syntax

nf : ∀ {s Γ} {a A : Tm s} → Γ ⊢ a ∷ A → Tm s
nf p = proj₁ (Semantics.normalization p)

nfTy : ∀ {s Γ} {A : Tm s} → Γ ⊢ A → Tm s
nfTy p = proj₁ (Semantics.normalizationTy p)

identity : ε ⊢ Lam object (Var 0) ∷ Pi object Nat Nat
identity = TmLam (natVarᶻ CEmp)

number : Obj
number = nf (TmApp identity (TmZero CEmp))

code : ε ⊢ Quote (Tuple₁ Zero) ∷ Bridge.Lift (Nat ▷ εₜ)
code = Bridge.QuoteIntro {Θ = Nat ▷ εₜ} (TmTuple₁ (TmZero CEmp))

quoted : Val
quoted = nf code

C = Bridge.Lift (Nat ▷ εₜ)
generator = Lam meta (Thunk (Ret 0 (Var 0)))

typed : ε ⊢ generator ∷ Pi meta C (U (Free 0 C [ drop 1 ]ₑ))
typed = let D = tmWfTy code
            body = tmTyConv' (TmRet (TmVarᶻ D)) (tyEqFreeSubst D (display D))
        in TmLam (TmThunk body)

program : ε ⊢ Force (generator ∙[ meta ] Quote (Tuple₁ Zero)) ∷ Free 0 C
program = let D = tmWfTy code
              X = tyFree D
          in TmForce X (TmTyConv (TmApp typed code) (forgetSuspendedArg D X code))

generated : Obj
generated = nf (TmSplice (tySig₁ (tyNat CEmp)) program)
```

The [natural number example](src/Otus/Examples/Nat.agda) goes in the other
direction. It splices an open code value into an object recursor. Substituting
a base of 2 and a quoted 1 lets the recursor compute 2 + 2 × 1 = 4.
