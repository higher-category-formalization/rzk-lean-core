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

`SpecifiedBoundary` records the corresponding input to a comprehension
model. Application to Reedy display maps requires proving that the
constructed family is again a Reedy display with the required size bound.
That lifting argument and the coherence of model coercions remain
downstream. [Reedy display closure](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/696)
· [Coercion coherence](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/554)
