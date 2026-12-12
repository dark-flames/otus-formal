# otus-formal

An Agda formalization of normalization by evaluation (NbE) for Otus, a
variant of Martin-Löf type theory (MLTT) with dependent functions, natural
numbers, cumulative universes, and explicit substitutions.

## Check the proofs

Tested with Agda 2.6.4.3 and the Agda standard library 2.1.
Register `standard-library.agda-lib` with Agda, then run `make` from the
repository root. The [entry point](src/Entry.agda) checks the syntax and both NbE proofs.

For an explicit check in safe mode without axiom K, run

```sh
agda --safe --without-K -i src src/Entry.agda
```

## Main theorems

Two well-typed terms of the same type in the same context are judgmentally
equal if and only if they have the same normal form.

The [NbE judgment](src/Otus/Semantics/Normal/Normalization.agda) `Γ ⊢ a ∷ A ⇓ n`
means that evaluating `a` in context `Γ` and reading back its value at type `A`
produces the term `n`.

- [`completeness`](src/Otus/Semantics/Completeness.agda) proves that
  judgmentally equal terms have a unique common normal form.
- [`correctness`](src/Otus/Semantics/Soundness.agda) proves that each
  well-typed term is judgmentally equal to its readback.

The corresponding theorems for types are `completenessTy` and `correctnessTy`.

## Nat-η on an open term

Let `c = Var 0` in the context `ε ◁ Nat`. Otus includes a
[Nat-η rule](src/Otus/Syntax/Typed/Base.agda) that lets the identity recursor
read back to its argument even when that argument is a variable.

| Input | [Readback](src/Otus/Semantics/Normal/Quote.agda) |
| --- | --- |
| `NatElim Nat Zero (Succ (Var 0)) c` | `c` |
| `NatElim Nat Zero (Var 0) c` | `NatElim Nat Zero (Var 0) c` |

Inside the step branch, `Var 0` names the recursive result. The first step
takes its successor. The second returns it directly.
