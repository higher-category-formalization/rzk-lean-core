# Bounded certificate replay

```sh
lake --wfail build
lake env lean tests/certificates/Bounded.lean
```

The executable checks cover the parent kernel entry point and the ordered declaration adapter. The positive cases include a variable whose annotation refers to an older variable and a declaration used by two later entries. The rejected cases exercise goal mismatch, malformed premises, insufficient height, changed valuation, unauthorized assumptions, missing and cyclic declaration references, and missing or mismatched named schema arguments.

Every proof premise is an inductive subtree of the certificate. The checker's only context changes come from inspecting an existing telescope or comparing the requested goal with the reconstructed goal. Named references check the entire level assignment and height, including references that come from schema arguments. The ordered adapter authorizes external assumptions and checks transitive closure through earlier entries.

A named schema argument consumes a reference to a separately named binding with an empty application argument list. To use a concrete application as a schematic value, first assign it its own declaration identity and replay the reference to that exact application in the new declaration. The focused cases check that two applications of the same schema with different footprints cannot both serve as evidence for one qualified named argument.

The relative replay contract establishes the judgment given derivability of the reported premises at the same limits. A raw exported certificate cannot supply this proof. The closed checker obtains unconditional derivability when replay yields an empty footprint. The declaration adapter reports its proof and schema-argument dependencies and leaves conversion support to a subsequent typed checker. Binding the supplied source identities and argument kinds to the actual source is tracked under [#557](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/557).
