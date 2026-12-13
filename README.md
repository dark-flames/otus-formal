# otus-formal

Otus is a two-level dependent type theory formalized in Agda. The inner
language is intensional Martin-Löf type theory (MLTT). The outer language
uses call-by-push-value (CBPV) to distinguish values from computations.
Both stages use **one [term family](src/Otus/Syntax/Untyped/Term.agda)**,
one [context](src/Otus/Syntax/Untyped/Context.agda) and one normalization
theorem. Two well-typed terms at the same type in the same context are
judgmentally equal exactly when their normal forms coincide.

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

| Stage | Terms and types | May bind a variable | Selected forms |
| --- | --- | --- | --- |
| Object | `Obj = Tm obj` | Yes | `ObjPi`, `Id`, `Refl`, `J`, `Nat`, `NatElim`, `Splice` |
| Meta | `Val = Tm val` | Yes | `U`, `Thunk`, `Lift`, `Quote` |
| Meta | `Comp = Tm cmp` | No | `CompPi`, `Force`, `F`, `Return`, `Let` |

All three sorts have cumulative predicative universes. A single de Bruijn
index counts both kinds of binder. Explicit substitutions and the
[evaluation environment](src/Otus/Semantics/Normal/Domain.agda) extend with
object terms or meta values. An object function accepts an object argument.
A computation function accepts a meta value. Both have judgmental β and η.
[Multi-argument functions](src/Otus/Syntax/Typed/Function.agda) curry a
nonempty telescope with the same derivation for `ObjPi` and `CompPi`.
The [object example](src/Otus/Examples/Sigma.agda) applies a function to
a number, a path from that number to itself and an empty tuple. The result
is the path.

- [Telescopes](src/Otus/Syntax/Typed/Telescope.agda) bind dependent fields
  from left to right. [Tuples](src/Otus/Syntax/Typed/Tuple.agda) have η
  when nonempty. `Tail r k` skips field `k` and all preceding fields.
  The final slice is empty even if the last [field stays neutral](src/Otus/Examples/Sigma.agda).
- [Identity types](src/Otus/Examples/Identity.agda) retain the carrier in
  `Id A a b` and the path type in `J A a b P d p` for type-directed readback.
  The motive has an independent universe level. Only `Refl` triggers β.
  Natural numbers model an inductive type at the object stage.
- `F A Θ` returns the nonempty telescope `A ▷ Θ`. Arity distinguishes
  multiple results from a single tuple. `LetBeta` substitutes all returned
  fields together. A stuck let retains its payload and result type so that
  readback can expand its continuation under further applications. The
  [CBPV examples](src/Otus/Examples/Computation.agda) distinguish both
  sides of F-η, let associativity and commuting let with application.
- `Lift Θ` codes an entire object record, including the empty one.
  `Splice (Quote r)` recovers `r`. A generator must first return a code
  value before it can be spliced. [Staging examples](src/Otus/Examples.agda)
  check mixed binding depths, η inside quotations, and the failure of
  Quote-η for neutral code.

## Normalization by evaluation

The [normalization judgments](src/Otus/Semantics/Normal/Normalization.agda)
cover terms and types at every sort. [Evaluation](src/Otus/Semantics/Normal/Eval.agda)
uses de Bruijn levels. [Readback](src/Otus/Semantics/Normal/Quote.agda)
converts them to indices at the current depth, including both stages.

| Property | Proofs |
| --- | --- |
| Typing recovers the context and type | [`tmWfCtx`](src/Otus/Syntax/Typed/Properties/Presupposition.agda), [`tmWfTy`](src/Otus/Syntax/Typed/Properties/Core.agda) |
| Lambda inversion and stability under context equality | [`lamTmInversion`](src/Otus/Syntax/Typed/Properties/Core.agda), [`tmStability`](src/Otus/Syntax/Typed/Properties/Context.agda) |
| Judgmentally equal inputs have a unique common readback | [`completeness` and `completenessTy`](src/Otus/Semantics/Completeness.agda) |
| Each typed input is judgmentally equal to its readback | [`correctness` and `correctnessTy`](src/Otus/Semantics/Soundness.agda) |
| Every typed input has a unique normal form | [`normalization` and `normalizationTy`](src/Otus/Semantics/Normalization.agda) |

For dependent application, follow the diagrams for
[context substitution](src/Otus/Syntax/Typed/Properties/Subst.agda#L243-L253),
[the result type](src/Otus/Syntax/Typed/Properties/Core.agda#L790-L800) and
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

number : Obj
number = nf (TmZero CEmp)

code : ε ⊢ Quote (Tuple₁ Zero) ∷ Bridge.Lift (Nat ▷ εₜ)
code = Bridge.QuoteIntro {Θ = Nat ▷ εₜ} (TmTuple₁ (TmZero CEmp))

quoted : Val
quoted = nf code

program : Comp
program = nf (TmRet {n = 0} code)
```

The [natural number example](src/Otus/Examples/Nat.agda) goes in the other
direction. It splices an open code value into an object recursor. Substituting
a base of 2 and a quoted 1 lets the recursor compute 2 + 2 × 1 = 4.
