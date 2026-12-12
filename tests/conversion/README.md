# Bounded invariant conversion

`Judgment.typeEq` checks both types at one classifier. `Judgment.termEq`
checks both terms at one common type, including a classifier at the top available level. Reflexivity, symmetry and transitivity
preserve those requirements. Level lifting retains the original judgment
and checks the new common classifier against the same valuation and stack
height. The corresponding validity relation requires equality of the actual
interpreted types or sections. The model soundness proof for converting
type equality to code equality needs coherent choices of codes for
interpreted types. Dependent congruence compares endpoints at a shared
carrier. A change of carrier requires an explicit typing cast.

| Rule family | Included comparisons |
|---|---|
| Primitive computation | Ordinary dependent application β, first and second sum projection β, guarded shape application β, and based identity elimination at reflexivity |
| η and empty domains | Ordinary Unit η and equality of typed sections on a contradictory face |
| Boundaries and covers | Forgetting computes at an entailed boundary. Each branch of a checked two-face cover computes under its guard. Equality on both faces glues at the common ambient type. |
| Congruence | Dependent function and sum types, a formed family at equal arguments, shape functions with the same guard, both identity endpoints, and restriction boundaries on the overlap of mutually entailed faces. Term congruence covers ordinary lambdas, application at a fixed argument or at invariantly equal arguments, and an explicit cast. |
| Unfolding | The raw fragment has no named constants. Environment-dependent unfolding belongs to the declaration-aware conversion certificates. |

The earlier `convTerm` and `convType` judgments record primitive comparisons.
The invariant rules import those comparisons with independently checked
endpoint formation and typing. Restriction introduction and two-branch
elimination can consume the invariant equality at their boundary or overlap.

Typing transport inserts the explicit coercion already present in the
elaborated core. An equality of telescope annotations supplies a checked
substitution that casts the changed variable from the new annotation
to the old one. Older variables keep their indices. Lifting that
substitution through a following binder reindexes the later annotation.
Typed ordinary and cube substitution, and refinement of the tope
assumptions, preserve every equality rule.

The empty-face test equates the codes `U₁` and `U₀` at a common higher
classifier on a contradictory face. The cast has type `U₀` at that
face, while literal universe classification stays predicative there.
This distinguishes the raw term from its explicitly elaborated cast.

## Variance controls

The first bad comparison in `ill-variance-all-equal` is the return of
`p : Id U R R` at `Id U R A`, where `R = A[TOP ↦ a]`. Its second
identity endpoint requires an invariant comparison of the two type
codes at `U`. Forgetting maps elements of `R` into `A`. In the
total-face Boolean display, a fiber of `R` has one chosen point and
the ambient fiber has both points. The two types therefore cannot have
equal interpretations in this example. The Lean construction checks
both identity types and the valid directed forgetting judgment. The
same raw lambda witness also realizes the identity at `R`, so a check
must retain the source and target as part of the judgment.
[Upstream reproduction](https://github.com/rzk-lang/rzk/blob/575d5954fec92e539f05511b2c7c1c9c3bc1ddf1/rzk/test/typecheck/cases/ill-variance-all-equal.rzk)

The positive comparisons include the upstream shape-function comparison under a guard, a reordered type-valued cover over
two interval coordinates, a conversion under refined topes and a cast
under a dependent ordinary binder. The pinned postfix Rzk rejects both
bad variance fixtures at 6:6 with `TypeErrorUnifyTerms` and accepts the
valid forgetting and conversion control. The Lean checks exercise
declarative conversion and a concrete model witness. Executable rejection
at the same rule is tracked by the conversion certificate checker.
[Source replay](../soundness/README.md) · [#689](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/689)

```sh
lake --wfail build
lake env lean tests/conversion/Examples.lean
lake env lean tests/restriction/Model.lean
python3 tests/soundness/run.py --checker lean
```
