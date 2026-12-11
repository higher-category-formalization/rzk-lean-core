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
analytic foundation's pullback theorem.

## Split comprehension

`RzkBridge.SplitDisplays` uses a local universe presentation. A type
over a bisimplicial context gives a small relative Reedy display and a
name into its base. Each actual display has an identity-named
presentation. The chosen context extension is the geometric pullback
of the display along the name, and morphisms of types are maps of
these extensions over the context. The context category has a terminal
object, and extension over a Reedy-fibrant context preserves fibrancy.
[Context tower and source audit](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/552#issuecomment-7627182917)

Reindexing keeps the display and precomposes the name, so the type
equalities come from categorical identity and associativity. The
cartesian map composes the context projection with the substitution
and retains the coordinate in the original display. Its type transports
preserve both projections. The jointly monic projections prove the
identity and composition equations in `Semantics.Comprehension`.
Independent geometric pullbacks are compared by a canonical isomorphism
over both legs. The concrete fiber equivalence supplies the size bound.

Run `lake env lean tests/SplitDisplays.lean` from `Bridge`. The example
uses a discrete two-point base with one and two points in its respective
fibers. It compares the two successive base changes with the composite
name, recovers the chosen section from the generic term, and checks
both projections at degree zero. The two points over the larger fiber
keep the same base and distinct display coordinates. The test's weighted-limit helper adapts Keima Akasaka's proof under
the retained MIT grant. [Upstream notice](tests/LEAN-FORMALIZATIONS-LICENSE-MIT)

Type former
closure, shape interpretation and the universe classifiers remain
separate stages of the construction.
