# otus-formal

Otus is a variant of Martin-Löf type theory (MLTT) formalized in Agda.
The development connects its [syntax](src/Otus/Syntax.agda) and
[semantics](src/Otus/Semantics.agda) through normalization by evaluation (NbE).
Two terms of the same type in the same context are judgmentally equal
if and only if they have the same normal form.

The proofs are written to be read step by step. Equational reasoning
shows the intermediate judgments, and diagrams beside the proofs explain
how the steps fit together.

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

## The Otus type system

The [raw syntax](src/Otus/Syntax/Untyped/Term.agda) uses de Bruijn indices.
Types and terms share the same syntax (`Type = Term`). The
[typing rules](src/Otus/Syntax/Typed/Base.agda) distinguish four judgments,
each with its own judgmental equality.

| Judgment | Meaning | Equality |
| --- | --- | --- |
| `⊢ Γ` | `Γ` is a well-formed context | `⊢ Γ ≡ⱼ Δ` |
| `Γ ⊢ A` | `Γ ⊢ A ∷ Univ u` for some level `u` | `Γ ⊢ A ≡ⱼ B` |
| `Γ ⊢ a ∷ A` | `a` has type `A` in `Γ` | `Γ ⊢ a ≡ⱼ b ∷ A` |
| `Γ ⊢ γ ⇒ Δ` | `γ` assigns terms in `Γ` to the variables of `Δ` | `Γ ⊢ γ ≡ⱼ δ ⇒ Δ` |

### Predicative, cumulative universes

- **Predicativity** places each universe `Univ u` in the next universe
  `Univ (lsuc u)` by `TmUniv`.
- **Cumulativity** lets a type inhabit higher universes. From `Γ ⊢ A ∷ Univ u`,
  `TmCum` derives `Γ ⊢ A ∷ Univ (lsuc u)` for the same `A`.

### Dependent functions

In `Pi A B`, the codomain `B` may depend on the argument bound in `Γ ◁ A`.
If `A` and `B` inhabit universes at levels `u` and `v` in their respective
contexts, `TmPi` places `Pi A B` at their maximum `u ⊔ᵤ v`.
Functions satisfy judgmental β and η (`TmEqPiBeta` and `TmEqPiEta`).

### Explicit substitutions

Substitution is part of the syntax. The rule `TmSubst` applies `γ` to both
a term and its type.

```text
  Δ ⊢ a ∷ A       Γ ⊢ γ ⇒ Δ
  ──────────────────────────
  Γ ⊢ a [ γ ]ₑ ∷ A [ γ ]ₑ
```

For example, applying `f ∷ Pi A B` to `a ∷ A` gives `f ∙ a` the type
`B [ idₛ ◀ a ]ₑ`. Under a binder, `lift γ` preserves the new variable
`Var 0` and weakens the terms supplied by `γ`.

To follow this example through the proofs, start with the
[context square](src/Otus/Syntax/Typed/Properties/Subst.agda#L246-L256)
in `liftSectionCommute`. Substituting into `B` reverses the arrows in
[the corresponding square of types](src/Otus/Syntax/Typed/Properties/Core.agda#L347-L357).
The same equality lets [`appTerm`](src/Otus/Semantics/Soundness/Rules/Pi.agda#L193-L205)
relate application to evaluation in an extended environment.

## Normalization by evaluation

The [NbE judgments](src/Otus/Semantics/Normal/Normalization.agda) relate
terms and types to their normal forms. For terms, `Γ ⊢ a ∷ A ⇓ n` records
three steps.

1. Reflect `Γ` into an environment with a fresh neutral variable for each binding.
2. [Evaluate](src/Otus/Semantics/Normal/Eval.agda) `A` and `a` in that environment.
3. [Read back](src/Otus/Semantics/Normal/Quote.agda) the value of `a` at the
   evaluated type to obtain `n`. At a function type, `RbLam` applies the value
   to a fresh variable and reads back the result under a lambda.

For types, `Γ ⊢ A ⇓ᵗʸ N` reads back the value of `A` directly. Both judgments
return a raw `Term`. The readback rules determine the shape of normal forms.

## Core theorems

### Syntax

| Property | Statement | Proofs |
| --- | --- | --- |
| Regularity | From `Γ ⊢ a ∷ A` recover both `⊢ Γ` and `Γ ⊢ A`. | [`tmWfCtx`](src/Otus/Syntax/Typed/Properties/Presupposition.agda), [`tmWfTy`](src/Otus/Syntax/Typed/Properties/Core.agda) |
| Inversion | From `Γ ⊢ Lam b ∷ T` recover `Γ ◁ A ⊢ b ∷ B` and a conversion from `Pi A B` to `T`. | [`lamTmInversion`](src/Otus/Syntax/Typed/Properties/Core.agda) |
| Stability | From `⊢ Γ ≡ⱼ Δ` and `Γ ⊢ a ∷ A` derive `Δ ⊢ a ∷ A`. | [`tmStability`](src/Otus/Syntax/Typed/Properties/Context.agda) |

The NbE proofs use a second presentation of the rules with explicit
well-formedness premises. [`tmFund`](src/Otus/Syntax/Typed/Presupposition/Fund.agda)
supplies these premises for a typing derivation, and
[`tmErase`](src/Otus/Syntax/Typed/Presupposition/Erase.agda) translates back.

### Semantics

| Property | Statement | Terms and types |
| --- | --- | --- |
| Completeness | Judgmentally equal inputs have a unique common readback. | [`completeness`](src/Otus/Semantics/Completeness.agda), `completenessTy` |
| Correctness | Each well-typed input is judgmentally equal to its readback. | [`correctness`](src/Otus/Semantics/Soundness.agda), `correctnessTy` |
| Normalization | Every well-typed term and every well-formed type has a unique readback. | [`normalization`](src/Otus/Semantics/Normalization.agda), `normalizationTy` |

Completeness interprets types as [partial equivalence relations](src/Otus/Semantics/Completeness/Relation/Univ.agda)
on values. The diagram in [`complete`](src/Otus/Semantics/Completeness/Validity.agda#L151-L160)
shows how related values yield a single readback.

Correctness uses a [gluing relation](src/Otus/Semantics/Soundness/Relation.agda)
to connect values to well-typed syntax. The diagram in
[`readInstance`](src/Otus/Semantics/Soundness/Environment.agda#L173-L183)
shows how determinism aligns the evaluation from the gluing proof with
the one in the NbE judgment.

If `Γ ⊢ a ∷ A` and `Γ ⊢ b ∷ A` and both read back to `n`, correctness gives
`Γ ⊢ a ≡ⱼ n ∷ A` and `Γ ⊢ b ≡ⱼ n ∷ A`. Symmetry and transitivity then give
`Γ ⊢ a ≡ⱼ b ∷ A`.

Normalization follows by applying completeness to reflexive equality.
Determinism (`nbeDet` and `nbeTyDet`) gives uniqueness under Agda's `_≡_`
on raw syntax.

## Extract normal forms

To use Otus in another project, register `otus.agda-lib` in the same
`libraries` file and add `otus` to your project's `depend` field.
[Entry](src/Entry.agda) exposes `Syntax` and `Semantics`. The first
projection of each normalization proof gives the normal form.

```agda
open import Entry
open import Data.Product using (proj₁)

nf : ∀ {Γ a A} → Γ Syntax.⊢ a ∷ A → Syntax.Term
nf p = proj₁ (Semantics.normalization p)

nfTy : ∀ {Γ A} → Γ Syntax.⊢ A → Syntax.Type
nfTy p = proj₁ (Semantics.normalizationTy p)
```
