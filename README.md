# otus-formal

Otus is a variant of Martin-Löf type theory (MLTT) formalized in Agda.
The development connects its [syntax](src/Otus/Syntax.agda) and
[semantics](src/Otus/Semantics.agda) through normalization by evaluation (NbE).
Two terms of the same type in the same context are judgmentally equal
if and only if they have the same normal form.

The proofs use equational reasoning and inline diagrams to make each
derivation easier to follow.

## Check the proofs

Use [Agda 2.9.0](https://github.com/agda/agda/releases/tag/v2.9.0) and the
[Agda standard library 2.4.1](https://github.com/agda/agda-stdlib/releases/tag/v2.4.1).
Add the absolute path to `standard-library.agda-lib` to the `libraries` file
in the directory printed by `agda --print-agda-app-dir`.

Run either command from the repository root.

```sh
make                  # Check syntax and semantics through src/Entry.agda
agda --build-library  # Check every module
```

[otus.agda-lib](otus.agda-lib) declares the dependency `standard-library-2.4`
and enables `--safe` and `--without-K` for both commands.

## Type system features

- Predicative, cumulative universes
- Dependent functions (Π-types) with judgmental β and η
- [Dependent telescopes and records](src/Otus/Syntax/Typed/Telescope.agda), including the empty telescope
- [Tuples, indexed projections and suffixes](src/Otus/Syntax/Typed/Tuple.agda) with η for nonempty tuples
- Intensional identity types with [based path induction and large elimination](src/Otus/Examples/Identity.agda)
- Explicit substitutions with weakening, extension, composition, and lifting
- De Bruijn indices and a shared [raw syntax](src/Otus/Syntax/Untyped/Term.agda) for terms and types
- [Judgmental equality](src/Otus/Syntax/Typed/Base.agda) for contexts, types, terms, and substitutions

## Normalization by evaluation

The [NbE judgments](src/Otus/Semantics/Normal/Normalization.agda) cover terms
(`Γ ⊢ a ∷ A ⇓ n`) and types (`Γ ⊢ A ⇓ᵗʸ N`). Both use
[evaluation](src/Otus/Semantics/Normal/Eval.agda) in the reflected context
and [readback](src/Otus/Semantics/Normal/Quote.agda) into raw syntax.

The syntax keeps the carrier in `Id A a b` for type-directed endpoint
readback. In `J A a b P d p`, the first three arguments annotate the type
of `p`. The [motive](src/Otus/Syntax/Typed/Properties/Identity.agda)
takes an endpoint and a path to it. Its universe is independent of the
carrier universe. Only `Refl` triggers computation. A neutral proof
leaves `J` stuck even when both endpoints coincide.

[Telescopes](src/Otus/Syntax/Untyped/Telescope.agda) bind fields from
left to right. `Sig` and `Tuple` elaborate to right-nested dependent pairs
ending in a singleton. `Proj r k` selects field `k` (starting at zero)
and `Tail r k` returns the fields after it. The last split always returns
the empty tuple as its suffix. A neutral field of empty tuple type
[stays neutral](src/Otus/Examples/Sigma.agda).

## Core theorems

### Syntax

| Property | Statement | Proofs |
| --- | --- | --- |
| Regularity | From `Γ ⊢ a ∷ A` recover both `⊢ Γ` and `Γ ⊢ A`. | [`tmWfCtx`](src/Otus/Syntax/Typed/Properties/Presupposition.agda), [`tmWfTy`](src/Otus/Syntax/Typed/Properties/Core.agda) |
| Inversion | From `Γ ⊢ Lam b ∷ T` recover `Γ ◁ A ⊢ b ∷ B` and a conversion from `Pi A B` to `T`. | [`lamTmInversion`](src/Otus/Syntax/Typed/Properties/Core.agda) |
| Stability | From `⊢ Γ ≡ⱼ Δ` and `Γ ⊢ a ∷ A` derive `Δ ⊢ a ∷ A`. | [`tmStability`](src/Otus/Syntax/Typed/Properties/Context.agda) |

The diagrams for dependent application connect
[context substitution](src/Otus/Syntax/Typed/Properties/Subst.agda#L246-L256),
[the result type](src/Otus/Syntax/Typed/Properties/Core.agda#L472-L482),
and [semantic application](src/Otus/Semantics/Soundness/Rules/Pi.agda#L193-L205).

### Semantics

| Property | Statement | Terms and types |
| --- | --- | --- |
| Completeness | Judgmentally equal inputs have a unique common readback. | [`completeness`](src/Otus/Semantics/Completeness.agda), `completenessTy` |
| Correctness | Each well-typed input is judgmentally equal to its readback. | [`correctness`](src/Otus/Semantics/Soundness.agda), `correctnessTy` |
| Normalization | Every well-typed term and every well-formed type has a unique readback. | [`normalization`](src/Otus/Semantics/Normalization.agda), `normalizationTy` |

The [completeness diagram](src/Otus/Semantics/Completeness/Validity.agda#L151-L160)
shows how related values share a readback. The
[correctness diagram](src/Otus/Semantics/Soundness/Environment.agda#L171-L181)
connects that readback to the original term.

## Dependent call-by-push-value

[Otus.CBPV](src/Otus/CBPV.agda) is a separate calculus. Its
[syntax](src/Otus/CBPV/Syntax/Untyped/Term.agda) indexes terms by polarity.
Only values occur in contexts and substitutions. The cumulative universes
`Uv` and `Uc` are connected by `U`, which turns a computation type into
a value type. Both polarities have [completeness](src/Otus/CBPV/Semantics/Completeness.agda),
[correctness](src/Otus/CBPV/Semantics/Soundness.agda) and
[unique normalization](src/Otus/CBPV/Semantics/Normalization.agda).

[Computation](src/Otus/CBPV/Computation.agda) takes a first field and a
possibly empty tail. `CompPi A Θ X` curries over `A ▷ Θ`. For `F A Θ`,
the kernel stores the number of additional results and a payload type.
A single result uses its own type. Multiple results share the dependent
tuple representation. Their arity distinguishes them from a single tuple.
`Let A Θ X t h` binds each field in `h`. The proof of `LetBeta` recovers
simultaneous substitution by the returned fields.

A [stuck let](src/Otus/CBPV/Semantics/Normal/Quote.agda) retains its payload
type and result type `X` for readback. An outer application can change the
final type, while the continuation still needs η-expansion at `X`.
The [examples](src/Otus/CBPV/Examples.agda) exhibit this case and refute
η for `F` and the empty tuple, associativity of let, and commuting let
with application. Run `agda --build-library` to check this calculus too.

## Two-level type theory

[Otus.TwoLevel](src/Otus/TwoLevel.agda) combines object MLTT with meta
CBPV in [one staged context](src/Otus/TwoLevel/Syntax/Untyped/Term.agda).
Object terms and meta values can bind variables. Both kinds of binder
advance the same de Bruijn index. Computations have their own sort.
The [completeness](src/Otus/TwoLevel/Semantics/Completeness.agda),
[correctness](src/Otus/TwoLevel/Semantics/Soundness.agda) and
[normalization](src/Otus/TwoLevel/Semantics/Normalization.agda) theorems
cover all three sorts, for both terms and types.

The [bridge](src/Otus/TwoLevel/Bridge.agda) defines `Lift Θ` as
`LiftT (Sig Θ)`. Splicing a quotation recovers the object record.
A neutral code stays distinct from a quotation of its splice.
[Readback](src/Otus/TwoLevel/Semantics/Normal/Quote.agda) expands
functions and nonempty records inside quotations at the current depth.

In the [staging example](src/Otus/TwoLevel/Examples.agda),
`Mixed.Generator` passes a quoted object variable through a computation.
`returned` recovers its value from the return equation. Only that value
is spliced back under the object binder. `Mixed.FunctionField` tests
readback with three binders and an empty captured environment.
`DependentCode` extracts an open identity proof from a code for a
dependent pair and shows that path induction stays stuck.
Run `agda --build-library` to check the examples, including the
[CBPV counterexamples](src/Otus/TwoLevel/Examples/Computation.agda)
in the combined theory.

## Extract normal forms

To use Otus in another project, register `otus.agda-lib` in the same
`libraries` file and add `otus` to your project's `depend` field.
[Entry](src/Entry.agda) exposes `Syntax` and `Semantics`. The first
projection of each normalization proof gives the normal form.

```agda
open import Entry
open import Otus.Utils

open Product using (proj₁)

nf : ∀ {Γ a A} → Γ Syntax.⊢ a ∷ A → Syntax.Term
nf p = proj₁ (Semantics.normalization p)

nfTy : ∀ {Γ A} → Γ Syntax.⊢ A → Syntax.Type
nfTy p = proj₁ (Semantics.normalizationTy p)
```
