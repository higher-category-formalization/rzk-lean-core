# Palomar Packaging Conventions (`rzk-lean-core`)

1. Zero `sorry` and zero custom `axiom` declarations on `main` (including no unproven type-constructor injectivity axioms).
2. Keep `RzkCore` strictly Mathlib-free so metatheory milestones (e.g., tope certificate soundness, core checker soundness) can be registered on Palomar with a minimal TCB.
3. Package publishable milestones under `palomar/<milestone>/` with `*Challenge.lean`, `*Solution.lean`, `comparator.json`, and `formalization.yaml`.
