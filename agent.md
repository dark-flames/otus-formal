# Maintaining otus-formal

Keep changes small and proofs readable. Preserve the MLTT architecture for
future 2LTT and CBPV extensions.

## Proof map

Start at [Entry](src/Entry.agda). Keep both public namespaces and qualify
collisions such as `Syntax.ctxExt` and `Semantics.ctxExt`.

| Under `src/Otus/` | Responsibility |
| --- | --- |
| `Syntax/Untyped` | De Bruijn terms, universes and explicit substitutions. `Type = Term`. |
| `Syntax/Typed` | Judgments in `Base`. Regularity, inversion and stability in `Properties`. |
| `Syntax/Typed/Presupposition` | `tmFund` makes well-formedness premises explicit for NbE. `tmErase` translates back. |
| `Semantics/Normal` | NbE by reflection, evaluation and type-directed readback into raw `Term`. |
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
- Nat-η is intentional. Keep `TmEqNatEta`, `readNatElim` and `readNatElimSound`
  aligned. For an open variable `c`, `NatElim Nat Zero (Succ (Var 0)) c`
  reads back to `c`. Replacing the step with `Var 0` preserves the eliminator.
- Match nearby patterns, constructor names and symbolic judgments. Name evidence
  after its judgment, e.g. `Γ⊢a∷A`. Distinguish Agda `≡`, judgmental `≡ⱼ` and semantic `~`.
- Reuse the `Reason` modules. For long proofs, name intermediate judgments,
  repeat distant signatures as comments and draw commuting diagrams where useful.
  See [liftSectionCommute](src/Otus/Syntax/Typed/Properties/Subst.agda#L246-L256).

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
