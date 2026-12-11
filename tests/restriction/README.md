# Single-face restrictions

```sh
lake --wfail build
lake env lean tests/restriction/Examples.lean
rzk typecheck --rstt-safe=off --json tests/restriction/release.rzk
rzk typecheck --rstt-safe=off --json tests/restriction/release-wrong-boundary.rzk
rzk typecheck --rstt-safe=off --json tests/restriction/release-off-face.rzk
rzk typecheck --rstt-safe=off --json tests/restriction/release-disjoint-face.rzk
```

The boundary type is checked in the context that assumes the ambient face.
Introduction requires a well-typed section over the whole context and
agreement with the boundary under the face. Forgetting applies a typed
subtype witness explicitly in the core. Rzk writes the same use without the
explicit coercion.

The Lean tests form a restriction whose boundary is a shape application
using the local guard. They type a forgotten restriction variable, compute
its boundary on the face, and preserve the equation under weakening and
specialization of the cube variable to zero. At the endpoint one, the
unrestricted context does not entail the zero face. The tested boundary
equation has no derivation there. This is a claim about derivability.

The Rzk v0.11.4 controls accept formation, forgetting and boundary
conversion at a nonconstant face and at zero. They reject a boundary of a
different type with `TypeErrorUnify` and reject the off-face reflexivity
check with `TypeErrorUnifyTerms`. A separate fixture records Rzk's
`TypeErrorTopeContextDisjoint` diagnostic for introduction at an empty
intersection. The declarative introduction admits the example with a
typed ambient section and a checked boundary equation under that
intersection. Elaborator correspondence retains this diagnostic as a
separate obligation. [Source correspondence](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/557)

Direct model interpretation and coherence
for restriction coercions remain in the single-face semantics and coercion
work units. [Restriction semantics](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/551)
· [Coercion coherence](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/554)
