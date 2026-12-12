# Implicit paths at universe codes

```sh
lake --wfail build
lake env lean -DwarningAsError=true tests/implicit-coercions/Audit.lean
lake env lean -DwarningAsError=true tests/source-correspondence/Replay.lean
```

[Hub #691](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/691)
uses the constrained-code argument in [the proof note](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/691#issuecomment-7629781028).
The permitted fragment consists of natural families of actual universe
sections over a fixed ambient shape context. It assumes the split decoded
universe laws. A guard is a predicate on substitutions closed under further
testing. Only guard inclusion on identical coordinates is supported for shape
variance. The input is transported by the inclusion proof at the same test.
The codomain comparison is required only there. For a common level, narrow
transports a prescribed value along the given equality of levels.

A primitive step must exhibit a weakly increasing level, contravariant guard
inclusion and a preimage for every retained boundary equation under the
specified universe lift. Composites keep all intermediate choices. The proof
compares the independently computed actions after erasing membership proofs.
It uses lift identity and composition, and naturality uses reindexing of lifts.
It never infers invariant conversion from directional inclusion.

[FiniteUniverses.lean](../../Semantics/Examples/FiniteUniverses.lean) has
two genuinely different routes, a proper face, two possible values away
from it, substitution into it, narrowing, and incompatible forced constants.
The parsed witness reads a variable at its original level. For that input the
interpretation is given independently and the two paths agree on the
result. The #557 connection requires an interpreted total source guard,
the same typed prefix and limits, and a separately checked derivation.
It does not assume validity at the *lifted* raw variable type.

These are maps of guarded families. Representation by arbitrary display
arrows, general dependent Π variance, shape permutations, hidden carrier
changes, modal casts, arbitrary conversions and changing the underlying
source elaboration are unsupported. No new object-language rule, checker
acceptance or global soundness principle is introduced.
