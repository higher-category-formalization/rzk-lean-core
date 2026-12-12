# Executable invariant conversion

`RzkCore.ConversionCertificate` checks explicit finite traces against the
invariant `typeEq` and `termEq` judgments. Each node computes its exact goal
and its ordered premises. For β steps it computes the substituted body
and type. It checks the cube sort and active guard for a shape application,
the appropriate boundary or branch under its guard, and the two relative
entailments and overlap equality for a restriction comparison. A refinement
supplies one entailment certificate for each original tope assumption.
Congruence, Unit η, empty-face equality, equivalence steps, and common
classifier lifting use the existing typed constructors.

A premise checker takes an exact judgment and returns its derivability
conditional on the dependencies it reports. The premise checker must
report every declaration and assumption it consults. The conversion checker checks
the raw scope and universe bounds of each goal. It rechecks every reported premise reference against the current
valuation, height, and scope. Declaration keys must resolve to the
exact earlier judgment. The ordered declaration checker authorizes
external assumptions. The verifier retains all accepted premise
dependencies. Use the bounded adapter for its supported typing
fragment or supply a stronger formation and typing checker. The closed
adapter accepts comparison traces with empty dependency lists.

The declaration adapter uses the same ordered environment, keys, level
valuation and height for the whole trace. A named unfolding cites the
already elaborated equality of a specific earlier declaration instance.
Its key and both endpoints must match. Binding source names and bodies to
those raw equality judgments belongs to elaboration. The raw core has no
new constant reduction rule. The trace reports its uses under conversion
dependencies. The ordinary argument pass reports the dependencies of
named schema arguments separately. The ordered checker verifies
authorization and computes the transitive report.

The replay has typed β and boundary checks, a reversed cover with
β-related branches, a refined guard check and ordered environment tests.
The two variance reductions use checked formation and typing witnesses
for both sides. The identity comparison requests invariant equality of
the second endpoint. The lambda comparison requests invariant equality
of the bodies at the common classifier under the binder. Both reject the
available directional forgetting witness at that premise. The Lean
fixture adapter supplies previously proved typing judgments for these
reduced programs. The upstream Rzk replay checks the exact source
fixtures and their intended diagnostic. [Pinned soundness suite](../soundness/README.md)

```sh
lake --wfail build
lake env lean tests/conversion-certificate/Replay.lean
python3 tests/soundness/run.py --checker lean
```

## Transport without inserting a cast

`verifyTransport` replays a `transport` root. The two ordered children
prove the original typing and invariant type equality at a common level.
Their dependency reports are composed by the same trace checker used for
comparisons. The public `verifyConversion` root still requires a type or
term equality.

The allowed target heads are application, either pair projection, Π, Σ,
Id, guarded product, restriction and Unit. They remain syntactically distinct from a bare
universe under both substitutions. A variable target could be replaced
by a universe and is therefore excluded too. The explicit `Derivable.cast`
remains available. Forgetting a restriction requires an explicit coercion
and gives no invariant equality.

Run `lake env lean -DwarningAsError=true tests/conversion-certificate/Transport.lean`.
The fixtures supply closed proofs for formation and introduction leaves.
The checker reconstructs the type comparison by β, symmetry and code
congruence for a function and a pair. The open example changes the actual
argument of the type redex by substitution. The focused cases cover the
head mismatch after the first five binders of the #699 root. #697 still
needs the complete verifier, both inverse-method derivations, the actual
declaration history and source mutation tests.

## Typed η comparison

[Hub #816](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/816)
adds two nodes. Both compare functions at the same annotated product and
require equality of their applications at a fresh variable. In order,
`piEta` checks domain formation, family formation in the extended
telescope, the two typings, and the equality in that telescope.
`shapeEta` checks family formation, both typings and the equality. The
family and the equality are checked under the full guarded cube extension.
The leaf checker does not get to select a different test argument or guard.

```sh
lake --wfail build
lake env lean -DwarningAsError=true tests/conversion-certificate/ProductEta.lean
lake env lean -DwarningAsError=true tests/conversion-certificate/GenericEdge.lean
```

The first fixture supplies a fixed table of checked context, formation
and typing leaves indexed by natural numbers. The submitted data contain
no Lean proofs. Each comparison requires a β node for the generic
application. Another well-typed β step uses an older variable and passes
on its own but fails as the η premise. Further controls change the guard,
type, orientation, supplied level bound or child list. The second fixture
distinguishes maps with identical endpoints. See the [additional model
hypotheses](../../Semantics/Initial.md). These tests do not replay the
whole source declaration or discharge the FunExt argument.

## Comparing restricted sections

Run `lake env lean -DwarningAsError=true tests/conversion-certificate/RestrictionComparison.lean`
after the build. In the first example the guard is instantiated to
`t = t`, while the restriction has face `t = 0`. A comparison at a
generic point uses ordinary β, same-point shape application congruence,
shape β and the explicit forget. Asking for boundary computation instead
fails. The second example reflects a comparison between two distinct
expressions through the very same forget. Both memberships are checked
separately. Mutations change the sort, guard evidence, restriction,
membership or equality and must be rejected.

## Dependent applications

For a function type `(x : A) → B x`, `appCongrAt` checks these three
premises in order.

1. The two functions are invariantly equal at this function type.
2. The arguments `a` and `b` are invariantly equal at `A`.
3. The fiber at `b` equals the fiber at `a` at the specified classifier.

The conclusion compares `f a` and `g b` in the fiber at `a`. If the
fibers differ syntactically, the left fiber must allow unchanged-term
transport. A variable or universe head fails that check. This keeps
the right application typed and the rule stable under term and cube
substitution. The fixed-argument rule `appCongr` still works without
a separate classifier premise.

The [Lean replay](../full-verify/Application.lean) compares a free
function on Unit at a free variable and at the canonical element.
The identity fiber depends on the argument. References to both the
functions and the arguments, including the repeated use under the
fiber comparison, are conversion dependencies. In the initial
evaluation the result uses the existing law for application.

Compare the application branches in
[the release](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Unify.hs#L375-L381)
and [the corrective pin](https://github.com/rzk-lang/rzk/blob/575d5954fec92e539f05511b2c7c1c9c3bc1ddf1/rzk/src/Rzk/TypeCheck/Unify.hs#L387-L392).
Both accept the [Unit control](../conversion/application-neutral.rzk).
They reject [unrelated heads](../conversion/application-other.rzk)
and [unrelated arguments](../conversion/application-distinct.rzk)
at different unification steps. The certificate explicitly requires
the fiber comparison. No claim about completeness of inference follows.

## Dependent pairs and projections

`pairCongr` checks both pairs at the same sum, compares the first entries
and compares the second entries in the left fiber. Each pair must also
typecheck with its own first entry. This is componentwise equality of
pairs. No pair η rule is assumed.

`fstCongr` and `sndCongr` compare projections of equal terms at one sum.
For `sndCongr`, prove equality of the right fiber with the left at one
classifier. Distinct fibers require unchanged-term transport into the
left fiber. For a pair consisting of a type and an element of that type,
the target is itself a first projection. Its outer constructor survives
term and cube substitution.

[Projection controls](../full-verify/Projections.lean) check this case,
transport to a second projection, a mismatched second-component proof
that is valid in the other fiber, and exact conversion dependencies.
Both Rzk pins compare the two components of a written pair and recurse
on the operand of matching projections in `Rzk/TypeCheck/Unify.hs`.

## Identity terms

Both revisions compare reflexivity endpoints and the six arguments of
`idJ` in `TypeCheck/Unify.hs` (fbd8b267 lines 430–446 and 575d5954
lines 441–457). The certificate fragment keeps the carrier, base point
and two-binder motive fixed. It compares the two methods at reflexivity,
the endpoints in the carrier and the two paths at the left endpoint.
Both eliminations require typing at the left result type. Similarly
`reflCongr` requires both reflexivities at the left identity type and
an equality between their arguments. When the right typing has a
different fiber the certificate must supply invariant transport.
Neither rule performs equality reflection or assumes that any two
proofs of an identity type are equal.

[IdentityCongruence](../full-verify/IdentityCongruence.lean) changes the
method, endpoint and path with a motive depending on both binders. It
distinguishes the method type and the two result types, checks exact
premise order and reports all five conversion dependencies.

The paired [Rzk fixtures](../conversion/) use neutral paths. In
`idj-congruence-fiber.rzk` the result depends on the first projection,
so the second component can change while the result remains in the
same fiber. Separate variants fail at method, endpoint and path.
`refl-congruence.rzk` uses a substituted definition and an explicit
ascription. Changing the endpoint function fails earlier at identity
formation. Replacing reflexivity with a neutral path fails at the
comparison itself.
