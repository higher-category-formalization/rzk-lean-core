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

## Comparing prescribed boundaries

[BoundaryChange](../../RzkCore/RestrictedReplay.lean) compares two nonempty
systems over one underlying type. Both lists have local typing and
pairwise coherence. There is no ambient coverage requirement. Each
intersection takes the same [checked cell](../recor/README.md) as a
restricted recOR, with the source guard first and the target guard second.

- `weaken v` checks that the source union covers the target union. Given
  v at the source restriction, its explicit cast to the underlying type
  satisfies all the target prescriptions. The checker builds this term
  with the target type. This does not add a primitive subtype rule.
- `invariant` additionally checks that the target covers the source.
  It proves type equality by restriction congruence, so reordering faces
  is admissible even on a partial boundary.

Both actions check underlying formation, source rows, target rows and
retained equations, in that order. Weakening first requires the section
typing as an additional child. [Lean controls](../full-verify/Boundaries.lean)
use a free restricted variable with distinct prescribed terms. Dropping
one endpoint succeeds for weakening and fails for equality. Swapping
the endpoints together with their values passes both coverage checks.

### Rzk comparisons

Compare [v0.11.4](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Unify.hs#L451-L474)
and [the pinned corrective revision](https://github.com/rzk-lang/rzk/blob/575d5954fec92e539f05511b2c7c1c9c3bc1ddf1/rzk/src/Rzk/TypeCheck/Unify.hs#L462-L485)
by running `rzk typecheck --rstt-safe=off` and `rzk typecheck --json`
on each file separately. Both versions agree on these controls.

The stronger type specifies four corners. Combining the two left
corners with identical value x preserves their union. Omitting the
upper right corner drops the prescription z. Comparisons inside
function types force the checker to compare the restrictions themselves.
The Lean plan implements the local comparison at a fixed underlying
type. The next section checks explicit transformations of functions and pairs.
General comparison of neutral families,
as well as elaborating the source terms, remain separate obligations.

| Comparison | Accepted | Rejected at line 5 |
| --- | --- | --- |
| Result of a function | [Drop z](compare-weaken.rzk) | [Restore z](compare-reverse.rzk) gives TypeErrorTopeNotSatisfied |
| Domain of a function | [Reverse the direction](compare-contra.rzk) | [Wrong direction](compare-contra-wrong.rzk) gives TypeErrorTopeNotSatisfied |
| Argument of a family | [Regroup and reorder](compare-invariant.rzk) | [Drop z](compare-invariant-wrong.rzk) gives TypeErrorTopeNotSatisfied |
| Equality in U | [Regroup and reorder](compare-equality.rzk) | [Drop z](compare-equality-wrong.rzk) gives TypeErrorTopeNotSatisfied |
| Value at a retained corner | [Keep x](compare-weaken.rzk) | [Replace x by z](compare-disagree.rzk) gives TypeErrorUnifyTerms |

## Explicit transformations through Π and Σ

[AdaptReplay](../../RzkCore/AdaptReplay.lean) checks a tree describing
how a given term at S produces a term at T. Each leaf keeps the same
type, casts by type equality, forgets a restriction or uses the finite
directed comparison above. The checker builds the actual term. Its
conclusion is a typing judgment for that term, without extending the
kernel's subtype or conversion relations.

- For functions, bind the **target** argument and transform it to the
  source domain. Weaken the original function under this binder, apply
  it to the transformed argument and transform the result. The source
  result family is instantiated at the argument actually passed.
- For pairs, transform the first projection. The old second projection
  uses the original first projection in its type. The target family
  uses the transformed first component.

Each product node asks for formation of the target domain and family,
then checks the two subtrees in order. The input term is checked once.
A leaf with an invariant type-equality premise cannot use one-way
coverage in its place. [Variance](../full-verify/Variance.lean) checks
both directions with two endpoint prescriptions versus one, including
a named corner equation under the new binder. The Rzk controls above
test variance under a function in both positions. These local explicit
terms do not certify the release unifier's inference or prove that
erasing casts preserves semantics. Modal binders and general neutral
family conversion remain separate obligations.

[Dependent controls](../full-verify/AdaptDependent.lean) use a free function
returning a dependent pair. Replacing either endpoint of the target
identity family by an ambient variable preserves formation and breaks
the required comparison. Run both files with
`lake env lean -DwarningAsError=true` after `lake --wfail build`.
