# `rzk-lean-core`

> **Organization Hub & AI Agents**: Part of [`higher-category-formalization`](https://github.com/higher-category-formalization).
> For the cross-repository Bilingual Blueprint, open problems, task queue (GitHub Issues), and LLM orchestration rules, start at [`synthetic-and-analytic-higher-categories`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories) (`AGENTS.md` → `okf/index.md`).

This Lean 4 project develops an independent verifier for a universe-stratified revision of Rzk and a proof that checked declarations hold in a specified model.

## What the code establishes

- [RzkCore](RzkCore) contains checked components for universe bounds, cubes, tope certificates, scope, substitution, bounded judgments and schematic instances. [Checking an ordered declaration history](RzkCore/Declarations.lean) uses a per-declaration verifier. [Indexed replay](RzkCore/Verify.lean) checks the [37 instantiated declarations for constant finality](tools/final-object/README.md#check-every-declaration) against an independently supplied source capture and trusted finite elaboration plan. Full-language elaboration and checking remain open.
- [Two interval sorts](tests/lattice/README.md) check bounded distributive lattice comparisons and the inclusion of directed points. Ordered cover is restricted to the directed sort.
- [Modal contexts](tests/modal/README.md) check accessibility at all three layers, typed substitution, dependent modal lets and head computation.
- [Locked case analysis](tests/modal/README.md#locked-case-analysis) checks generated modal methods, disjunction coverage and conversion on overlaps.
- [Resolved patterns](tests/patterns/README.md) translate tuple binders to typed projections and compile checked branches in constructor order.
- [Unindexed path constructors](tests/paths/README.md) check endpoint images, dependent methods and generated propositional computation types under explicit realization premises.
- [Semantics](Semantics) develops split comprehension, section reindexing and decoded universe interfaces. [Ordinary dependent types](Semantics/DependentTypes.lean) give the split data and derive stability of the section operations. [Local validity](Semantics/DependentValidity.lean) ties them to raw judgments at one valuation and height, assuming the relevant classifier closure and interpreter equations. [Examples](Semantics/Examples/DependentTypes.lean) exercise the same inputs in the kernel and in a two-level family model. [Initial soundness](Semantics/Initial.md) proves the [model contract](Semantics/Soundness.lean) for all current rules under explicit evaluation and realization hypotheses. The [raw bisimplicial data](Semantics/Bisimplicial.lean) still need a concrete interpretation with the required laws.

## Roadmap

[Hub #5](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5) integrates the initial rules. [Hub #31](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/31) connects certificate replay and a concrete model to the first final-object and Yoneda transports. [Hub #530](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/530) tracks the stronger result for every admitted rule, checked imports and all recorded assumptions, followed by replay of both Rzk libraries.

The [planned Bridge package](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/675) imports the kernel and the shared analytic foundation downstream. This keeps both foundations independently buildable. See [the Lane C guide](AGENTS.md) for the queue and review steps.

## Palomar Hygiene

- Zero `sorry` and zero custom `axiom` declarations on `main`.
- `RzkCore` stays permanently Mathlib-free.

## Build

```sh
lake build
```
