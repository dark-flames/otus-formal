# otus-formal

Otus is a variant of Martin-Löf type theory (MLTT) with dependent functions,
natural numbers, cumulative universes, and explicit substitutions. This Agda
formalization develops its [syntactic metatheory](src/Otus/Syntax.agda) and
proves [normalization by evaluation (NbE)](src/Otus/Semantics.agda) complete
and correct.

## Check the proofs

Use [Agda 2.9.0](https://github.com/agda/agda/releases/tag/v2.9.0) and the
[Agda standard library 2.4.1](https://github.com/agda/agda-stdlib/releases/tag/v2.4.1).
Add the absolute path to `standard-library.agda-lib` to the `libraries` file
in the directory printed by `agda --print-agda-app-dir`. This release uses
the library name `standard-library-2.4` in [otus.agda-lib](otus.agda-lib).

Run `make` from the repository root to check both developments through
[Entry](src/Entry.agda), or `agda --build-library` to check every module.
The library enables `--without-K` and `--safe` by default.

To use Otus from another project, register `otus.agda-lib` in the same
`libraries` file and add `otus` to your project's `depend` field.
`open import Entry` brings two modules into scope. Use `Syntax.ctxExt` for
context formation and `Semantics.ctxExt` for semantic context equality.
The main NbE theorems are `Semantics.completeness` and `Semantics.correctness`.

## Syntax and metatheory

The [raw syntax](src/Otus/Syntax/Untyped/Term.agda) uses de Bruijn indices.
Types are terms (`Type = Term`). The [typing rules](src/Otus/Syntax/Typed/Base.agda)
define four kinds of judgment, each with its own judgmental equality.

| Judgment | Meaning | Equality |
| --- | --- | --- |
| `⊢ Γ` | `Γ` is a well-formed context | `⊢ Γ ≡ⱼ Δ` |
| `Γ ⊢ A` | `Γ ⊢ A ∷ Univ u` for some level `u` | `Γ ⊢ A ≡ⱼ B` |
| `Γ ⊢ a ∷ A` | `a` has type `A` in `Γ` | `Γ ⊢ a ≡ⱼ b ∷ A` |
| `Γ ⊢ γ ⇒ Δ` | `γ` assigns terms in `Γ` to the variables of `Δ` | `Γ ⊢ γ ≡ⱼ δ ⇒ Δ` |

For example, `TmSubst` applies a substitution to both a term and its type.

```text
  Δ ⊢ a ∷ A       Γ ⊢ γ ⇒ Δ
  ──────────────────────────
  Γ ⊢ a [ γ ]ₑ ∷ A [ γ ]ₑ
```

The main syntactic results include regularity, inversion, and stability.

- [`tmWfTy`](src/Otus/Syntax/Typed/Properties/Core.agda) derives `Γ ⊢ A` from
  `Γ ⊢ a ∷ A`. In the same module, `lamTmInversion` recovers the typing of a
  lambda's body even after conversion or universe cumulativity.
- [`tmStability`](src/Otus/Syntax/Typed/Properties/Context.agda) transports
  typing across equal contexts.
- [`liftDropComm`](src/Otus/Syntax/Typed/Properties/Subst.agda) shows how
  substitution commutes with weakening under a binder.

The NbE proofs use a second presentation of the rules with explicit
well-formedness premises. For a lambda, [`tmFund`](src/Otus/Syntax/Typed/Presupposition/Fund.agda)
recovers `Γ ⊢ A` from the typing derivation `Γ ◁ A ⊢ b ∷ B` of its body.
[`tmErase`](src/Otus/Syntax/Typed/Presupposition/Erase.agda) translates back.

## Semantics and normalization

Two well-typed terms of the same type in the same context are judgmentally
equal if and only if they have the same normal form.

The [NbE judgment](src/Otus/Semantics/Normal/Normalization.agda) `Γ ⊢ a ∷ A ⇓ n`
means that evaluating `a` in context `Γ` and reading back its value at type `A`
produces the term `n`. For types, `Γ ⊢ A ⇓ᵗʸ N` gives the readback `N` of `A`.

| Terms | Types | Result |
| --- | --- | --- |
| [`completeness`](src/Otus/Semantics/Completeness.agda) | `completenessTy` | Judgmentally equal inputs have a unique common readback. |
| [`correctness`](src/Otus/Semantics/Soundness.agda) | `correctnessTy` | Each well-typed input is judgmentally equal to its readback. |
| [`normalization`](src/Otus/Semantics/Normalization.agda) | `normalizationTy` | Every well-typed term and every well-formed type has a unique readback. |

The normalization proofs apply completeness to the reflexive equality of
a term or type with itself. Determinism gives uniqueness under Agda's
`_≡_` on raw syntax. Use `proj₁` to extract the normal form from the proof.

```agda
open import Entry
open import Data.Product using (proj₁)

nf : ∀ {Γ a A} → Γ Syntax.⊢ a ∷ A → Syntax.Term
nf p = proj₁ (Semantics.normalization p)

nfTy : ∀ {Γ A} → Γ Syntax.⊢ A → Syntax.Type
nfTy p = proj₁ (Semantics.normalizationTy p)
```

## Nat-η from syntax to readback

Let `Γ = ε ◁ Nat` and `c = Var 0`. The rule [`TmEqNatEta`](src/Otus/Syntax/Typed/Base.agda)
makes the identity recursor judgmentally equal to its argument even on an open term.

```text
Γ ⊢ NatElim Nat Zero (Succ (Var 0)) c ≡ⱼ c ∷ Nat
```

Inside the step branch, `Var 0` names the recursive result.
[`readNatElim`](src/Otus/Semantics/Normal/Quote.agda) recognizes the identity
recursor when the step takes the successor of that result.

| Input | Readback |
| --- | --- |
| `NatElim Nat Zero (Succ (Var 0)) c` | `c` |
| `NatElim Nat Zero (Var 0) c` | `NatElim Nat Zero (Var 0) c` |
