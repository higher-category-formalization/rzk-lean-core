# `rzk-lean-core`

> **Organization Hub & AI Agents**: Part of [`higher-category-formalization`](https://github.com/higher-category-formalization).
> For the cross-repository Bilingual Blueprint, open problems, task queue (GitHub Issues), and LLM orchestration rules, start at [`synthetic-and-analytic-higher-categories`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories) (`AGENTS.md` → `okf/index.md`).

Universe-stratified **Rzk Core** verifier (strictly Mathlib-free) and **Path 2 (CCTT)** direct comprehension-category semantics / bisimplicial set model in **Lean 4**, part of the `higher-category-formalization` Organization.

## Modules

- **`RzkCore` (Mathlib-free)**:
  - `RzkCore.Universe`: object-level universe hierarchy (`Level`) & decidable constraint checker (`LevelConstraint.check_sound`)
  - `RzkCore.Cube`: cube layer ($\Xi$)
  - `RzkCore.Tope`: tope entailment ($\Xi \mid \Phi \vdash \psi$), proof certificates (`TopeCert`), and verified checker (`verifyTopeCert_sound`)
  - `RzkCore.Syntax` & `RzkCore.Judgment`: 3-layer contexts, free-standing restrictions, coercive subtyping, `♭`/`ᵒᵖ` modality hooks, and `CertifyingChecker`
- **`Semantics` (Path 2 — CCTT + Bisimplicial Model)**:
  - `Semantics.CCTT`: `SplitComprehensionCat`, `CCTTWithShapes`, `UniverseStack`
  - `Semantics.Soundness`: `ModelInterpretation`, `IsSoundModel`
  - `Semantics.Bisimplicial`: `BisimplicialSet` skeleton ready to connect to `lean-formalizations`

## Palomar Hygiene

- Zero `sorry` and zero custom `axiom` declarations on `main`.
- `RzkCore` stays permanently Mathlib-free.

## Build

```sh
lake build
```
