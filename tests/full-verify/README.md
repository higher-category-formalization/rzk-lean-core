# Ordinary certificate replay

Run from the Core repository with Lean 4.35.0.

```sh
lake --wfail build
lake env lean -DwarningAsError=true tests/full-verify/Ordinary.lean
python3 -B tests/soundness/run.py --checker lean
```

The [paired runner](../soundness/README.md) also compares pinned release
`fbd8b2676c1aeabdad4ec3fc4df8b0948218584a` with the fixes through
`575d5954fec92e539f05511b2c7c1c9c3bc1ddf1`. Keep the [#682 matrix](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/682#issuecomment-7638456687)
and [#705](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/705)
open for comparison as the language grows.

| Resolved judgment | Replay branch | Controls |
| --- | --- | --- |
| Ordinary contexts, scope, variables, stratified universes, Π, Σ, identity | `Rule.core` through `Verify.compile` at the instance valuation | Formation at the successor succeeds. A self-membership tree fails at its formation premise. The full Hurkens fixture runs on the two upstream baselines. |
| Unit, ordinary let, Σ second-component conversion | `unitType`, `unit`, `letTerm`, `fstBeta`, `sndConvert` | Empty stack, missing extension and substitution in the typed body and transport to a nonconstant identity fiber |
| Directed cubes, guarded Π, one boundary, binary covered split, empty elimination | Shared shape, restriction and split plans plus `recBot` | Empty versus inhabited context, wrong face on a conversion dependency |
| Subtyping and explicit coercion | `subRefl`, `subConv`, `forget`, `coerce` | Ordered premises and unchanged target checked separately |
| Primitive comparisons and invariant conversion | `convType`, `convTerm`, `piCongr`, `familyCongr`, `refineType`, `refineTerm`, shared `ConversionRule.plan` | The two identity types form. Both endpoint proofs check. A valid forgetting map fails in the equality slot. |
| Supplied instances, named references and assumptions | `replay`, `checkSchemaReferences`, `run`, `project` | Transitive reports through a conversion, valuation change, cycle, missing proof, unauthorized parameter and incorrect reference count |

The caller supplies the resolved instances and signature environment.
The verifier checks the declared prefix kinds, scope and levels, and
resolves named schema references. It does not elaborate raw arguments
or prove the supplied signature from source. Ordinary rule plans consume
their exact ordered premises. The conversion ledger contains references
under a comparison, an explicit conversion plan, `subConv` or
`sndConvert`. Other proof references and named schema arguments go to
the proof ledger. Reports describe the submitted tree. Source-level
elaborator consultations remain a separate input of BR-1.

`closed_sound` removes the earlier declarations by induction. With an
allowlist, `project` needs the judgments of the allowed assumptions at
their own bounds. Permission alone cannot derive a postulate.

The [point](../inductive/), [path](../paths/), [shape](../realization/),
[pattern](../patterns/), [lock](../modal/) and [mixed interval](../lattice/)
checkers still have separate judgments. In particular the recursive-flat
and sharp-disjunction regressions exercise their lock-aware checker.
Combining generated entries, mixed terms, modal restrictions, and their
dependencies in one derivation remains work for #705. No claim of
full-profile coverage, upstream implementation verification or model
soundness follows from these tests.
