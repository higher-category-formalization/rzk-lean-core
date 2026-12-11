# Reedy model and transport package

The repository root builds the `RzkCore` and abstract `Semantics` libraries on Lean 4.35.0. This downstream package imports them through the parent path and imports the analytic foundation at the full commit pinned in `lakefile.toml`. The two Lake manifests give the dependency graphs for their respective builds.

```sh
lake build
cd Bridge
lake build
```

The parent and downstream commands start from the root of a fresh checkout. The analytic foundation pins Mathlib to v4.35.0. Use a replacement foundation pin only after verifying the imports and the downstream build on the shared Lean toolchain.

Concrete Reedy semantics and comparisons with the analytic realization belong here. The foundation owns reusable theorems about simplicial sets, Reedy fibrations and complete Segal spaces. The parent `Semantics` library owns the abstract split comprehension operations used to specify what the concrete model must implement. The parent package has an empty Lake dependency list.

The analytic foundation's `BisimplicialSet` is `SimplicialObject SSet`. It has the identity and composition laws in each direction. `Semantics.BisimplicialSet` stores bisimplices and restriction operations, with the laws recorded by `IsDiagram`. The Bridge uses the lawful foundation type directly. [Foundation theorem at the pin](https://github.com/higher-category-formalization/lean-formalizations/blob/0bb42177c82e871c4fb893f1091acb0057179442/LeanFormalizations/CompleteSegalSpaces/CompleteSegalPullbacks.lean#L40-L50)

## Small Reedy displays

`RzkBridge.BisimplicialPullback` sends any actual cartesian square to a
pullback of types in each bidegree. Over a specified bisimplex of the
new base, the two pullback legs identify the projection fiber with the
corresponding fiber of the original display. The equivalence commutes
with restriction in the horizontal and vertical directions, using the
natural identification of the new basepoint. The resulting small Reedy
display has the original cardinal bound after the explicit universe
lifts. Its cartesian square records the two actual projections.

Run `lake env lean tests/Fibers.lean` from `Bridge`. The example pulls
back a discrete two-point base along the transposition. The two fibers
are inhabited and empty at different vertices, and both satisfy the
finite size bound. The fiber comparison itself uses only the cartesian
square. The Reedy package adds the original fibration hypothesis and the
analytic foundation's pullback theorem. The split choices of comprehension
and the comparison of induced display operations remain in the Bridge
queue. [Split Reedy displays](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/686)
