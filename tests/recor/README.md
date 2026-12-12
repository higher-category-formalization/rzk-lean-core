# Ordinary tope elimination

```sh
lake --wfail build
lake env lean tests/recor/Examples.lean
rzk typecheck --rstt-safe=off --json tests/recor/release.rzk
rzk typecheck --rstt-safe=off --json tests/recor/release-uncovered.rzk
rzk typecheck --rstt-safe=off --json tests/recor/release-overlap.rzk
```

The two-branch rule checks the expected type and each branch under
its guard. The branches agree at that type on their intersection, and
their union covers the current tope context. An entailment of a
guard gives typed computation at the corresponding branch. Ordinary
weakening, cube substitution, and tope refinement preserve the
required judgments.

The Lean example uses a domain consisting of the two endpoints, with
different terms on each endpoint. Agreement holds on the empty
overlap. Refining the domain to one endpoint gives its computation,
and the proof survives cube specialization. The nondegenerate interval
edge shows why the endpoints alone cannot cover the unrestricted
interval. The overlap rejection uses two typed terms on the same
inhabited face, and the unrefined example has no left branch computation.

Rzk v0.11.4 accepts the refinement and postcomposition controls and
rejects the uncovered and incoherent cases. The exact tagged tree has
`happy-tope-rec-and-restrict.rzk`. The filename
`happy-recor-decided-at-refinement.rzk` cited by #544 is absent at that
revision. The committed standalone controls include both refined endpoints,
specialization to zero, and a postcomposed boundary at a multi-face
type. Lean checks the two-branch core with one expected type. Rzk also
prunes vacuous restriction faces during branch checking and computes
a common syntactic branch even before a guard is entailed. The last section below gives local replay rules for both features. [Tagged recOR and restriction fixture](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/test/typecheck/cases/happy-tope-rec-and-restrict.rzk)
· [Pinned branch checking](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Judgements.hs#L923-L954)
· [Pinned evaluation](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Eval.hs#L1338-L1343)

## Nonempty lists of branches

[FaceReplay](../../RzkCore/FaceReplay.lean) accepts one or more resolved
arms at a fixed ordinary type. A singleton returns its branch once the
checker verifies the guard. For each longer list, the outer binary case
uses the first guard and the disjunction of the remaining guards. The
first branch must agree with the compiled suffix on their intersection.
The checker also checks each remaining overlap in the original ambient
context. A proof that relies on an extra, contradictory head guard cannot
justify the same comparison on the larger suffix overlap.

The original `Rule.faceList` certificate asks for stronger evidence than
pairwise comparisons. The theorem `Faces.coherent` recovers typed agreement
of any two original branches under their guards. `Faces.derive` proves
computation at any active branch after adding sorted face hypotheses.
`FaceStep.plan` can request either typing or a specified computation. Empty
elimination uses `Rule.recBot`. See below for restricted expected types and common-value computation.

Run both Lean files with `lake env lean -DwarningAsError=true` and check
each Rzk file separately with `rzk typecheck --json`.

| Input | Expected result |
| --- | --- |
| [Faces](../full-verify/Faces.lean) | Singleton and four-arm computation, duplicate guards, exact conversion ledger and malformed trees |
| [FaceBranches](../full-verify/FaceBranches.lean) | Three branches, inhabited suffix overlap, distinct computations and separate proof and conversion ledgers |
| [Release control](release-three.rzk) | Each of the three branches computes |
| [Missing coverage](release-three-uncovered.rzk) | TypeErrorTopeNotSatisfied on line 4, since the second coordinate need not be an endpoint |
| [Incompatible suffix](release-three-overlap.rzk) | TypeErrorUnifyTerms on line 3, since the last two branches disagree at one |

### Original guards and later refinement

The [release branch check](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Judgements.hs#L924-L942)
calls [checkTopeAgainstContext](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Eval.hs#L966-L978)
on each original guard. In a consistent context, even a redundant guard
must meet the context. The [three live arms](release-three-live.rzk)
pass. Changing just the last guard to the opposite endpoint gives
[TypeErrorTopeContextDisjoint on line 3](release-three-disjoint.rzk).
The earlier guards already cover the context in both examples.

For this reason `Rule.faceList` requires a separate admission certificate.
Supply one closed cube substitution per arm in source order. Under that
substitution, supply a proof of the guard followed by proofs of all the
ambient topes in order. An explicit proof of ambient contradiction
licenses the release exception. `FaceStep.admitted` recovers these facts
from a successful plan. `Admission.notDisjoint` uses the horizontal interval
to exclude any proof of disjointness in a consistent ambient context.
This checks supplied witnesses and makes no completeness claim for
finding them or for the release solver.

The resolved input gives the number of face hypotheses added since the
source site. Use zero for a new case. Scope, liveness, coverage, branch
typing and overlaps are checked at the original site. Only selection may
use the additional hypotheses. The later context can therefore exclude
a sibling, as in [FaceBranches](../full-verify/FaceBranches.lean).
Authenticating the original site against source bytes remains an
elaboration obligation. Internal binary derivations retain their logical
meaning under arbitrary well-sorted refinements.

Run `lake env lean -DwarningAsError=true tests/full-verify/Admission.lean`
for the explicit rejection theorem and the contradictory-context control.

### Pairwise input

`Rule.facePairs` accepts the same guards, admission, coverage and optional
computation request as `Rule.faceList`. After type formation, give each
branch typing followed by its equations with all later branches, in
order. For three branches the children after formation are

```text
type₁   eq₁₂   eq₁₃   type₂   eq₂₃   type₃
```

An equation uses the first guard followed by the second, so the second
guard is the newest hypothesis. `Faces.assemble` derives the equations
with compiled suffixes by applying typed equality on a cover.
[FaceBranches](../full-verify/FaceBranches.lean) exercises both layouts
on the same terms. Omitting the last comparison, borrowing a proof
of emptiness from an extra hypothesis or reusing the wrong pair fails.

## Checking recOR against a finite restriction

[RestrictedReplay](../../RzkCore/RestrictedReplay.lean) checks two nonempty
lists at the same underlying type. The branches have to meet the original
site unless it is contradictory, and together they must cover it.
The prescriptions may cover only a part of that site.

For `Rule.restrictedCase`, give underlying type formation, the pairwise
rows of the branches, the pairwise rows of the prescriptions and finally
the equations for the retained intersections. The cells are ordered
first by branch and then by prescription. Each occurrence needs a cell.

- `keep` checks admission of the prescription in the branch context and
  consumes an equation under the branch guard followed by the prescription.
- `prune` verifies a contradiction under these same two guards. The checker
  derives the missing equation from emptiness and both local typings.
  It consumes no proof child for this cell.

The resulting term has the original restriction on the whole union.
The proof glues the local equations using the branch cover. Even a row
with no remaining prescriptions still needs a well-typed branch.
This is a resolved certificate for ordinary terms at one underlying type.
It checks the supplied decisions. It does not infer them or implement
the release elaborator's handling of holes or nested restrictions.

## Common-value computation

`Rule.commonCase` takes formation, typing of the proposed common value in
the ambient context and the ordinary pairwise rows. It checks coverage,
guard admission and exact equality of every resolved value with that
value. The resulting typed equation follows by cover equality without
selecting a guard. Equality of core syntax is a sufficient condition here.
The theorem does not identify the core syntax test with Rzk's treatment
of annotations or implement arbitrary weak head normalization.

Run `lake env lean -DwarningAsError=true tests/full-verify/Boundaries.lean`.
For the release controls run `rzk typecheck --rstt-safe=off` and
`rzk typecheck --json` on each file separately.

| Control | Expected on v0.11.4 |
| --- | --- |
| [Three disjoint branches](release-prune.rzk) | Each branch meets its own prescription |
| [Wrong last value](release-prune-wrong.rzk) | TypeErrorUnifyTerms at line 6, with only the third prescription retained |
| [Identical functions](release-common.rzk) | The expected type reduces enough to check the lambda |
| [One alias](release-common-alias.rzk) | The alias admits the identity separately, but the lambda under the cover fails with TypeErrorUnexpectedLambda at line 9 |
| [Joint cover](release-probe-cover.rzk) | Both endpoints together cover this site |
| [Left](release-probe-left.rzk) and [right](release-probe-right.rzk) separately | TypeErrorTopeNotSatisfied at line 4 in each file |

The pinned [branch checker](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Judgements.hs#L924-L957)
prunes faces under the local guard when [checking a restricted target](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Judgements.hs#L987-L1005).
The [evaluator](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Eval.hs#L1338-L1343)
tries a matching guard before the common-value shortcut.
