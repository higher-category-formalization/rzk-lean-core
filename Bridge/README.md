# Reedy model and transport package

The repository root builds the `RzkCore` and abstract `Semantics` libraries on Lean 4.35.0. This downstream package imports them through the parent path and imports the analytic foundation at the full commit pinned in `lakefile.toml`. The two Lake manifests give the dependency graphs for their respective builds.

```sh
lake build
cd Bridge
lake build
```

The parent and downstream commands start from the root of a fresh checkout. The analytic foundation pins Mathlib to v4.35.0. Use a replacement foundation pin only after verifying the imports and the downstream build on the shared Lean toolchain.

Concrete Reedy semantics and comparisons with the analytic realization belong here. The foundation owns reusable theorems about simplicial sets, Reedy fibrations and complete Segal spaces. The parent `Semantics` library owns the abstract split comprehension operations used to specify what the concrete model must implement. The parent package has an empty Lake dependency list.

The analytic foundation's `BisimplicialSet` is `SimplicialObject SSet`. It has the identity and composition laws in each direction. `Semantics.BisimplicialSet` records only the underlying bisimplices and restriction operations. The import smoke test uses the lawful foundation type directly and checks base change on the actual pullback legs by applying `isReedyFibration_of_isPullback`. Constructing comprehension from those pullbacks and comparing its operations with analytic maps are later work under [#31](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/31). [Foundation theorem at the pin](https://github.com/higher-category-formalization/lean-formalizations/blob/0bb42177c82e871c4fb893f1091acb0057179442/LeanFormalizations/CompleteSegalSpaces/CompleteSegalPullbacks.lean#L40-L50)
