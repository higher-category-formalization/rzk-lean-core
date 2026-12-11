# Restriction displays with a specified boundary

```sh
lake --wfail build
lake env lean tests/restriction/Model.lean
```

Start with a bisimplicial display over a context, a stable face subobject,
and an actual section over that subobject. A point of the restricted
display must agree with the prescribed section after every operator that
takes its base into the face. Testing composites makes the condition
stable under restriction of simplices.

An ambient section over any test context lifts uniquely to the restricted
display exactly when its values agree on the pulled-back face. The
identity operator gives the boundary equation for a forgotten section.
Naturality proves the agreement required to construct the lift.

The chosen pullback has two coordinates with an equality over the base.
Reindexing pulls back the type, the face, and the actual boundary
section. The comparison of the two resulting displays is an isomorphism
over the new base. Its maps retain the same coordinates and transport the
membership proofs. The forgetful square commutes strictly after this
comparison. The proof uses the diagram laws and naturality of the display,
the face inclusion, and the section.

The total-face tests distinguish two boundary values of one ambient
display. The empty face admits both values. The proper-face test checks
that an edge outside the zero face is still constrained by its zero
vertex. Pullback along the zero endpoint makes that proper face total.

## Explicit forgetting chains

A `RealizedForgetting` witness packages the formed source types and their
given concrete interpretations. The identity and single forgetting rules
are the instances of `Derivable.subRefl` and `Derivable.restrictForget`
at their typed endpoints. Composition requires a common source expression
and display at the intermediate step. Its interpretation composes the
actual maps over the base. Each forgetting map is an inclusion of the
boundary-constrained total space.

`ForgettingPath.chain` erases identities and uses associative append to
record the ordered boundaries. Paths with the same chain give the same
map over the context. Pullback preserves this map, with the comparison
from the pulled-back restriction to the restriction at the freshly
reindexed boundary at each step. This applies along any base map of
bisimplicial diagrams, including when that map interprets a cube or
ordinary substitution. The two-layer test uses a proper zero face and a
total face. It forms both restrictions in the bounded kernel, checks the
composite at an edge with a zero vertex, and specializes the entire chain
along the zero endpoint.

```sh
rzk typecheck --rstt-safe=off --json tests/restriction/invariant-lambda-boundary.rzk
rzk typecheck --rstt-safe=off --json tests/restriction/ill-variance-lambda-boundary.rzk
```

The negative fixture is copied unchanged from Nikolai Kudasov and the Rzk
contributors' invariant-conversion revision
`0fb6ad33a45d2e155fe06f6f9a6d148267f8ed72`. It compares the type-valued
functions returning `A` and `A [TOP ↦ a]` on a total face. The inclusion
of the latter into the former justifies forgetting an element. Comparing
the functions at their boundary requires invariant conversion of their
type-valued bodies. Both the pinned revision and `575d5954fec92e539f05511b2c7c1c9c3bc1ddf1`
reject the negative fixture with `TypeErrorUnifyTerms` at 6:6. Rzk v0.11.4
(`fbd8b2676c1aeabdad4ec3fc4df8b0948218584a`) accepts it. All three accept
the control, whose body and boundary both return the same restricted type.
[Upstream fixture](https://github.com/rzk-lang/rzk/blob/0fb6ad33a45d2e155fe06f6f9a6d148267f8ed72/rzk/test/typecheck/cases/ill-variance-lambda-boundary.rzk)
· [Rzk BSD-3-Clause license](RZK-LICENSE)

`SpecifiedBoundary` records the corresponding input to a comprehension
model. Assembly of a global interpretation still requires a coherent
assignment of displays and sections to syntax, Reedy closure of the
restricted displays, and the stipulated size bounds. Coherence for
genuinely different chains, implicit function variance, cumulativity,
and boundary conversion require further rules and model theorems.
[Reedy display closure](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/696)
· [Invariant conversion](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/680)
