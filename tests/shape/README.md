# Shape contexts and tope semantics

```sh
lake --wfail build
lake env lean tests/shape/Semantics.lean
```

At each bisimplicial degree, the interval has a bounded total order with
distinct endpoints. Restrictions preserve the endpoints and order. The
standard horizontal interval supplies these laws: its points are the monotone
maps `[p] → [1]`, ordered pointwise, with trivial vertical restriction.
Each map has a single threshold, so two maps from the same `[p]` are
comparable at the whole simplex.

Sorted cube terms induce natural maps. The tests interpret both ordered
faces of the square and show that each has a point outside the other. They
also check the empty endpoint intersection, the edge outside the union of
its endpoints, and the pullback of a guard on an already restricted domain.
The semantic entailment theorem covers the declarative rules, and the
certificate corollary uses the existing verifier's scope and soundness
theorems. Malformed terms have only the fallback evaluation used in the
proof about raw reflexivity rules. Certificate acceptance still checks
their cube sorts.

`ShapeRealization` states what a comprehension model supplies to use these
shape diagrams as the bases of its interpreted telescopes. The subobjects
and their pullbacks here concern the cube and tope layers. Interpretation of
guarded dependent types, their sections and their computation belongs to
the follow-up unit. [Guarded family interpretation](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/551)
