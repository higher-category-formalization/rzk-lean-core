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

The concrete model and the fixed-chain coherence of restriction forgetting
are exercised in [Model.lean](Model.lean). The source replay also covers the
invariance of lambda boundaries. [Model and replay](MODEL.md)

## Finite boundary systems

[BoundaryReplay](../../RzkCore/BoundaryReplay.lean) interprets a nonempty
list of prescriptions as one restriction on their union. The boundary
is a nested ordinary recOR. Its guards cover that union even when they
do not cover the ambient context. The section still has to typecheck
over the entire original context.

`Rule.boundaries` checks [pairwise agreement](../recor/README.md)
at the supplied site. Only `introduce` requires guard admission.
[Type formation](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Judgements.hs#L1909-L1916)
checks each local typing and pairwise coherence even when one face
is disjoint from the context. An existing variable of this type
can still compute at another active face. Each action ends with formation of the underlying
type followed by the pairwise rows. The required prefix depends on the action.

| Action | Additional children before formation | Result |
| --- | --- | --- |
| `form` | None | Formation of the restriction |
| `introduce t` | Ambient typing of t, then one equation with each prescription under its own guard | t at the restricted type |
| `compute t arm cert` | Typing of t at the restricted type | Forgetting t gives the selected prescription |

Computation checks the exact arm and a proof of its guard. Added face
hypotheses may select a boundary of a previously checked term. They
cannot justify missing premises at the original site. The checker
consumes this site as resolved input and does not recover it from syntax.

Run `lake env lean -DwarningAsError=true tests/full-verify/Boundaries.lean`
and `rzk typecheck --json` separately on each file below with v0.11.4.

| Source | Expected result |
| --- | --- |
| [Localized type and variable](release-localized.rzk) | Formation and the right endpoint of a variable pass with i = 1 already assumed |
| [Localized fresh section](release-localized-fresh.rzk) | TypeErrorTopeContextDisjoint on line 4 despite both prescribed values being the section |
| [Endpoints](release-endpoints.rzk) | The section, forgetting and right endpoint of an existing section pass |
| [Wrong right endpoint](release-endpoints-wrong.rzk) | TypeErrorTopeNotSatisfied on line 4 when the constant left value replaces the section |
| [Fresh application](release-endpoints-disjoint.rzk) | TypeErrorTopeContextDisjoint on line 11 when passing the section as a fresh argument under the right guard |

In the last file, checking a new argument at the restricted type
[visits each prescription](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Judgements.hs#L988-L1005).
The left endpoint is [disjoint from the local context](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Eval.hs#L966-L978).
Computing the boundary of the already typed variable in the first file
does not require that argument check. See [recOR](../recor/README.md) for checked pruning under a branch guard.
Elaboration of nested restrictions remains open.
