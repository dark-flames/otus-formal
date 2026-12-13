# Maintaining otus-formal

Keep changes small and proofs readable. Preserve the shared syntax and proofs
for object MLTT and meta CBPV.

## Proof map

Start at [Entry](src/Entry.agda). Keep the public namespaces and qualify
collisions such as `Syntax.ctxExt` and `Semantics.ctxExt`.

| Under `src/Otus/` | Responsibility |
| --- | --- |
| `Syntax/Untyped` | One family `Tm s` for terms and types, with `obj`, `val` and `cmp` sorts. |
| `Syntax/Typed` | Judgments in `Base`. Regularity, inversion and stability in `Properties`. |
| `Syntax/Typed/Presupposition` | `tmFund` makes well-formedness premises explicit for NbE. `tmErase` translates back. |
| `Computation.agda` and `Bridge.agda` | Derived CBPV and staging rules over the shared syntax. |
| `Semantics/Normal` | NbE by reflection, evaluation and type-directed readback into the same `Tm s`. |
| `Semantics/Completeness.agda` | `completeness` uses partial equivalence relations to give judgmentally equal inputs a unique common readback. |
| `Semantics/Soundness.agda` | `correctness` uses gluing to prove each well-typed input judgmentally equal to its readback. |
| `Semantics/Normalization.agda` | `normalization` derives unique readback from completeness on reflexive equality and determinism. |

Maintain the type counterparts `completenessTy`, `correctnessTy` and
`normalizationTy`. For new rules, check both typing presentations,
evaluation, readback and both semantic `Fundamental.agda` files.

## Proof conventions

- Import the standard library and Agda primitives only in [Otus.Utils](src/Otus/Utils.agda).
  Extend its existing submodules, then use `open import Otus.Utils`.
- Keep `--safe --without-K`. No holes, postulates, fuel or termination overrides.
- Keep universes predicative and cumulative. `U-in-U i` places `Uᵢ` at level `i + 1`.
- When changing an equality rule, check readback on open neutral terms as
  well as on constructors. Keep completeness and correctness in sync.

## Write proofs for human readers

- Write judgments and semantic relations as they would appear in a handwritten
  proof. Use symbolic notation and lay out premises above the conclusion.
  Match nearby constructor names and pattern matching.
- Prefer Unicode names that mirror the proposition each proof establishes.
  For example, use `Γ⊢a∷A` for `Γ ⊢ a ∷ A` and `ρ~θ` for `ρ ~ θ ∈ ⟦Ctx⟧ Γ`.
  Distinguish Agda equality `≡`, judgmental equality `≡ⱼ` and semantic relations `~`.
- Split long or deeply nested applications into named intermediate steps
  with `let`. Bind the premises in proof order, then use them in the final
  rule application. See [`completeness`](src/Otus/Semantics/Completeness.agda).
- Reuse the `Reason` modules for equational chains. When a signature is far
  from its definition, repeat it in a comment above the clauses.
  Add commuting diagrams where they clarify a proof.
  See [liftSectionCommute](src/Otus/Syntax/Typed/Properties/Subst.agda#L243-L253).

For NbE proof style, see the [paper](https://users-cs.au.dk/birke/papers/implementing-modal-dependent-type-theory-conf.pdf)
and [technical report](https://www.danielgratzer.com/papers/2019-implementing-modal-dependent-type-theory-tech-report.pdf).

## Verify and deliver

Use the [README](README.md) toolchain. From the repository root, check the
entry point and all modules in a fresh copy without the existing `_build`.

```sh
git diff --check &&
check_dir=$(mktemp -d) &&
cp -R src Makefile otus.agda-lib "$check_dir/" &&
(cd "$check_dir" && make && agda --build-library)
```

- `make` checks `Entry`. `agda --build-library` also checks unimported modules.
- Keep the README concise and in English. Check examples and diagram links
  when exports or line numbers change. Keep `.vscode/` and `_build/` ignored.
- Report milestones briefly. Respect read-only requests. For authorized work,
  sign each focused commit with `git commit -S`, include the trailer
  `Co-authored-by: Codex <noreply@openai.com>` and push to the agreed branch.
