# Modal contexts and computation

[ModalContext](../../RzkCore/ModalContext.lean) implements the local
four-mode calculus selected in [Hub #667](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/667#issuecomment-7641101513).
Reference revision `fbd8b2676c1aeabdad4ec3fc4df8b0948218584a` (Rzk 0.11.4),
`docs/docs/en/reference/modalities.rzk.md` and the following files
under `rzk/src/Rzk/TypeCheck/`.

* `Context.hs` 478–546 defines composition, access and lock accumulation.
  A mode must coerce to the accumulated lock. Flat is below identity and
  opposite, both below sharp. Identity and opposite are incomparable.
  Compose from the binder out to the use. The first flat or sharp absorbs
  the rest. Two successive opposites cancel. A new binder starts at identity.
  Local cube slots, face hypotheses and term slots all accumulate the
  same lock. To invert a directed atom, check access to the face and each
  coordinate under opposite, exchange endpoints, flip variable polarity
  and reverse both comparisons (including equality, as in `Eval.hs` 1633–1655). Double opposite restores all three layers.
  See the locked case analysis below for the supported guard fragment.
* `Judgements.hs` 1829–1866 checks a modal let. Its scrutinee has type
  `box m A` under lock e. Its motive B is a type in a context extended
  by the box at mode e. A named family C is represented by B(z) = C z.
  The body binds a content x at e·m and must have type B(intro m x).
  The result is B(value). A constant motive uses the weakened result type.
  We require this explicit information even for neutral elimination. We do
  not infer a family by substituting an unavailable content into a result.
* `Eval.hs` 108–114 distinguishes neutral extraction for right adjoints.
  Here extraction is derived using let. Inside the target locked context
  the outer mode of this let is respectively identity, opposite or flat
  for identity, opposite or sharp. The two inequalities used by
  `extract_locked` hold for every enclosing lock. No such neutral
  right-adjoint operation or η rule is available for flat. Ordinary flat
  extraction can use the accessible content in the original context.
  Both let and function β are typed and commute with substitution.

## What the checker accepts

A telescope is newest first. Each type is checked under its own binder
lock in the older prefix. Universe levels are explicit natural numbers,
with successor for the universe and maximum for products and sums.
`verify` checks this telescope, the source at the exact proposed type and
either structural equality or one annotated head β step to the requested
target. `verify_sound`, `Comparison.typed` and `Has.synthesized` give both
typed endpoints. Use `verify` on external input. `infer` alone assumes a
context, and `step` alone only contracts syntax.

`Admissible` requires typed images at every possible later lock. The
identity-on-indices map from a flat binder to an ordinary binder fails
this test even when both variables can be read immediately. The proof
lifts a substitution through a binder by weakening its old images.
It treats a motive and its branch in their distinct extensions.

[Upstream #396](https://github.com/rzk-lang/rzk/pull/396) was open at
`aa4e980072ca3ff0af42b00b1c086f9d4494d84e` when checked. Its reported
unification gaps motivate the explicit mode checks on applications,
Π and Σ domains, lambda annotations, pair arguments and modal let values.
These comparisons are deliberately conservative. Two different redexes
with a common reduct require separate computation steps. No directed
HIT rules from the patch are used. We omit unrestricted projections and
destructuring of modal Σ fields, which could bypass a lock. See the
[Hub #694 counterexamples](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/694#issuecomment-7630333058).

This is a resolved fragment with its own syntax and judgments. It leaves
full conversion, top-level declarations, source elaboration and combined
replay to #705 and #708. It does not change the initial soundness theorem
or claim a concrete interpretation. A stable modal model including a
Reedy-fibrant flat display and its elimination laws remains open.

## Conversion traces

[ModalConversion](../../RzkCore/ModalConversion.lean) extends the
one-step comparison by explicit symmetry and transitivity. Lambda
bodies are compared under the same binder. Neutral modal lets keep
both modes, the domain, motive and value fixed and compare branches in
the content context. Congruence substitutes related arguments into
a single typed body. A variable may occur repeatedly or under another
binder. Its argument comparison runs at the binder lock. The two
instances of the synthesized result type must coincide syntactically.

`EqAt.typed` retains typing at both ends. `EqAt.subst` lifts through
every admissible substitution in the unbounded judgment. A substituted
trace requires a new height check. `Conversion.verify_sound` gives a
bounded derivation of the submitted trace, including intermediate
terms and even discarded arguments. These traces have no declaration
references. `Ordered.CheckedAt.conversions` retains their evidence
separately when projecting the command stream to the locked checker.

[Lean tests](../full-verify/ModalConversion.lean) compare reductions
under flat introduction, lambdas and stuck lets. They also compare
types at beta-related indices. Both Rzk pins go on to use the type
conversion in [a dependent result](conv-dependent-result.rzk) and
[a function type](conv-binder-mode.rzk). The Lean trace checks the
type equality itself. Synthesis still uses exact types and does not
transport a term implicitly between different fibers. The other
paired cases distinguish two neutral inputs, altered binder modes
and inaccessible arguments. The head computations follow Eval.hs
at fbd8b267 and 575d5954.

## Reproduction

Run `lake --wfail build`, then
`lake env lean -DwarningAsError=true tests/modal/Locks.lean`.
Run `rzk typecheck` separately on each fixture. The eight positive
commands include dependent induction and both computation witnesses.
`trapped.rzk` and `order.rzk` should fail at variable access and
`binder.rzk` should fail on the changed function domain mode.

## Locked case analysis

[ModalElimination](../../RzkCore/ModalElimination.lean) uses the corrected
[match rules](https://github.com/rzk-lang/rzk/blob/575d5954fec92e539f05511b2c7c1c9c3bc1ddf1/docs/docs/en/reference/match.rzk.md)
and [disjunction controls](https://github.com/rzk-lang/rzk/pull/378).
Run `lake env lean -DwarningAsError=true` on [Match.lean](Match.lean)
and [Cases.lean](Cases.lean) after the build. The [manifest](../soundness/manifest.json)
runs both files and checks the pinned upstream cases separately.

### Methods and motives

The caller fixes the resolved declaration kind, original field annotations
and source identities. For a checked ordinary point signature the modal
pass derives a local presentation with opaque slots for the parameters
(newest first, at the matching modality), a crisp natural number type,
the specialized family D and the point constructors in declaration order.
The last constructor is nearest. A point field can be a parameter element
or a natural number. These are type fields. The declaration check in
`Decl.hs` 754–780 excludes every nonidentity mode on them before
specialization, even if flat matching would erase that distinction.
The generated telescope must itself check.

* Identity uses the ordinary pattern compiler. The other modes reject
  recursive and path signatures. Sharp requires exactly one constructor.
  Indexed families and equality fields report unsupported in this pass.
* Check the subject at D under μ. Check the motive at level zero over
  a fresh variable at μ. Generate one method per constructor in order.
  Its body is abstracted over fields at μ·ν. Its type instantiates the
  motive at the constructor applied at each original ν. Verify both the
  dependent type and the entire annotated abstraction. A constant target
  is weakened under the subject binder. A successful plan stores the
  resulting typing derivations, exact goal and branch permutation.
* For total Shape, a checked `RealizedShape.Formation` at TOP supplies
  the one-point schema. The separate cube schema permits a telescope
  of independent fields of this same cube with their original modes.
  Both have precisely one constructor. Its slot precedes D and then J.
  In this first-order encoding the private J slot can appear only as
  the domain of a Π. Check every supplied local signature, subject,
  motive, result and method under its own binder depth. Method inputs
  admit rigid applications, boxes, introductions, Π and constants.
  Passing J to an ordinary type consumer or returning a cube as the
  result type is rejected. There is no general cube-to-type coercion.
  [The consumer](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/simplicial-hott/02-simplicial-type-theory.rzk.md#L645-L652)
  is replayed as a neutral let with a nested match. The let binds q at flat,
  the match subject is q under flat and the method must return
  B (mod flat (point x)) for x at flat. The outer result must be B t.
  For the Rzk control put line 574 and lines 645–652 of that pinned file
  after `#lang rzk-1` and run `rzk typecheck --rstt-safe=off`.

### Guards and boundaries

Work at a fixed base telescope with two sorted coordinate kinds, signed
endpoints and projections, equality, order, top, bottom, intersection,
union and vertex sharp. Polarity records the orientation of resolved
coordinates under duality. A negative variable is read under an
additional opposite lock, as in unflip (mod op i). Inverting a guard
preserves access after this lock change. Lattice expressions and opaque sieves are
outside this certificate format. Testing all Boolean row lists overapproximates
the legal probes, so a failed certificate alone never proves non-inclusion.
The generic two-vertex edge in Cases is a concrete failure.

Atoms hold at every row. A union needs one side on the whole probe.
Sharp checks its contents separately at each row. A rows certificate
exhausts its named coordinates by substituting both endpoints, then checks
that no free coordinates remain. This proves a pointwise implication.
Only a vertex-determined conclusion or a sharp lock allows this proof
to finish the goal. Other certificates split an actual union, select
an alternative, introduce a pair or project a conjunct.

`Guard.recompute` starts from the original premise at the accumulated
lock, inverts opposite atoms, discards premises at flat and checks
access again. Sharp tests singleton probes of the original coordinates.
The transposed conclusion is bracketed. Introducing fresh coordinates
requires a fresh base. The all-future-lock condition governs coordinate
replacement. The judgment is stable even when the certificate needs new
coordinate numbers.

`Cases.check` takes the already local premise, term and cube contexts
and optional local boundary as inputs. These are fixed by the caller.
The split cannot declare equations. A boundary means its two ambient
terms agree at the given type on each of the two specified faces at
this stage. Each branch is an ambient typed term restricted to a domain.
The checker verifies domain availability under its own face, coverage,
and identity or boundary conversion under **both** faces. The gluing
theorem assumes the local equations hold and proves agreement in any
such interpretation. Reusing a boundary at another stage fails.
The restricted z in the pinned conversion example is represented by an
ordinary variable and these two local equations.

The proofs cover the resolved judgments above. General source elaboration,
a unified verifier, recursive modal semantics and a stable display model
remain separate obligations. The initial soundness theorem is unchanged.

### Explicit type annotations and mixed splits

At fbd8b267 and 575d5954, see `rzk/src/Rzk/TypeCheck/Judgements.hs`
929–939 for recOR and 1904–1907 (release) or 1911–1914 (postfix) for
TypeAsc. [conv-ascribe.rzk](conv-ascribe.rzk) separates a wrong index in
the annotation from a wrong expected type at the consumer. In
[conv-split.rzk](conv-split.rzk), a flat let and an application agree
under sharp, and the two indices of the family compute to a common term.
The controls change one arm, the expected index or the covering premise.
[conv-split-domain.rzk](conv-split-domain.rzk) uses a nested one-arm
recOR to require a domain on the right face. Reversing its inequality
breaks availability. Rzk checks coherence on the overlap. The
[Lean tests](../full-verify/ModalAscription.lean) use the stronger
whole-context comparison for these branches.

Both pins call `checkTopeAgainstContext` on each branch. Under the premise
`i = 1`, [the same face](conv-split-reachable.rzk) is reachable but
[the opposite endpoint](conv-split-disjoint.rzk) and
[bottom](conv-split-empty.rzk) are rejected even though the other arm
covers the premise. Converted splits require a concrete Boolean point
per face satisfying the premise. These points can differ. This is a
sufficient check which excludes contradictory premises as well.

### Reboxing under a lock

The [Lean replays](../full-verify/ModalEta.lean) use the right-adjoint
modes in `Context.hs` (fbd8b267 and 575d5954) and the eta cases in
`rzk/test/typecheck/cases/happy-modal-basics.rzk`. They check a modal
let with constant weakened motive whose body returns the newly bound
content in a box of the same mode. Both endpoints must typecheck.
The let uses the scrutinee under the outer lock. Its content is bound
at the composite of the outer and inner modes, in that order.
The other endpoint uses the same scrutinee in the original context.
These are explicit typed equations. They do not identify the results
of different normalization strategies.

[Identity](eta-id.rzk), [opposite](eta-op.rzk), [sharp](eta-sharp.rzk)
and [sharp through opposite](eta-locked.rzk) admit this comparison.
The controls change only the right neutral or check the left term on
its own. For [flat](eta-flat.rzk), the [reboxing](eta-flat-typed.rzk)
typechecks but the neutral equation fails on both pins. A constructed
flat box still computes by β. Substitution in the unbounded comparison
can replace a variable by a constructor. Bounded replay rechecks its
arguments even when they are discarded.

### Consuming a converted argument

[ModalApplication](../../RzkCore/ModalApplication.lean) checks the
explicit annotation and the inferred function domain in succession.
Both comparisons run under the argument lock. The result must be the
codomain instantiated with the original argument and must independently
form at the same level. The resulting `Applied` judgment is stable
under admissible substitution. Applications whose result needs further
implicit conversions are outside this rule. Raw `Has.app` still
requires an exact domain.

The [Lean examples](../full-verify/ModalApplication.lean) cover the
[annotated argument](conv-ascribe.rzk) and both the wrong annotation and
the wrong consumer. The [dependent case](consume-dependent.rzk) checks
the output index separately. The [constant result](consume-accessible.rzk)
isolates the argument lock, so making the variable
[inaccessible](consume-inaccessible.rzk) fails at the argument on line 6.
The ordered checker retains the certificates through `CheckedAt.localValid`.
These commands have no global references.

### Comparing dependent codomains

For [Π](binder-pi.rzk) and [Σ](binder-sigma.rzk), the two open bodies
apply the same family to a boxed index. Under the binder, the identity
application and the flat let both reduce to the bound variable. Replacing
that variable by an outer constant or changing the family breaks the
comparison. Separate controls fix a constant body and change only the
binder mode.

The [Lean traces](../full-verify/ModalBinders.lean) require the same
mode, syntactically identical domain and one universe level for both
bodies. They check the domain under its lock and the bodies in the
extended context. This rule covers ordinary type binders. It does not
transport a body across a converted domain.

### Nonempty mixed covers

[MixedCover](../../RzkCore/MixedCover.lean) checks a nonempty list of
branches. Each supplies a Boolean point meeting the premise and face, a
proof of availability on the entire face under that premise, and a typed
comparison with the first term under the ambient lock. This gives pairwise
agreement even away from overlaps. A shared type comparison changes the
source to the declared target. The checker can reject terms that agree
only on the overlap. It does not remove vacuous faces.

The [three-way Rzk case](multi-three.rzk) uses one directed coordinate
and two auxiliary ones under sharp. Changing the middle or last value,
making a face empty or using the wrong result type fails. A pointwise
[join](multi-uncovered.rzk) fails to cover the vertex. A nested
[restriction](multi-domain.rzk) checks the order of the coordinates.
The [Lean controls](../full-verify/MixedCover.lean) additionally distinguish
a point from a domain proof, check the locked, vertex and local views and
use a dependent family. Ordered projection keeps the coverage problem.
The original ordered evidence retains every arm and its comparison.

### Identity types under locks

The [Lean examples](../full-verify/ModalIdentity.lean) use explicit
carriers and check both endpoints in the current context. For dependent
`idJ`, the motive binds the new endpoint first, then the path to it.
The base case uses the original point and reflexivity. The result uses
the given endpoint and path. Raw computation requires reflexivity with
the exact carrier and point. The height audit visits the motive under
both binders and the path even when the result ignores it.

The [dependent motive](identity-j.rzk) compares the bound path with
itself. Changing the [base case](identity-j-base.rzk), the
[path argument](identity-j-wrong-path.rzk) or the
[result](identity-j-result.rzk) fails. For the lock check, a
[constant motive](identity-j-accessible.rzk) keeps the path out of
the result, so the [inaccessible path](identity-j-inaccessible.rzk)
fails in the body. [Computation](identity-j-beta.rzk) identifies
the result with the supplied base, never with an unrelated variable.
These are checks of resolved terms. General implicit conversion of
motives and endpoints is still open.

### Ordinary projections inside a lock

An ordinary Σ binder permits both projections when the pair is
accessible. Changing the [flat pair variable](projection-first.rzk)
to an [ordinary one](projection-first-inaccessible.rzk) blocks access.
The [second projection](projection-second.rzk) substitutes the first
projection into the open fiber. Reversing its endpoints or replacing
the first projection with a constant fails.

For a [constructed pair](projection-dependent.rzk), the field can
have a type syntactically distinct from that of its projection.
`Ascribed.sndPair` uses first projection β to convert the fibers in
both directions. The [Lean traces](../full-verify/ModalProjection.lean)
check each direction through ordered replay. Raw second projection β
requires identical result types. This check does not identify terms
across an arbitrary type conversion.

Both Rzk pins accept the first projections with a
[flat](projection-flat.rzk), [opposite](projection-op.rzk) or
[sharp](projection-sharp.rzk) Σ binder. The Lean fragment excludes
all three modes for either projection because of the lock issue
in [#694](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/694#issuecomment-7630333058).
These are documented differences in scope.

### Binary branch admission

Both pins check each original face of a binary `recOR` against its
ambient premise. The [two endpoints](site-both.rzk) can be witnessed
at different points. A face [extending outside the premise](site-overhang.rzk)
is legal if it meets the premise somewhere. A [dead left](site-dead-left.rzk)
or [dead right](site-dead-right.rzk) arm fails even if the other arm
covers the entire premise. So does a [bottom face](site-bottom.rzk)
in a consistent context. [Missing coverage](site-miss.rzk) fails a
different check.

The admission check is vacuous if the **premise** is
[bottom](site-absurd.rzk) or [contains a contradictory conjunct](site-absurd-and.rzk).
The Lean checker accepts a structural proof of this contradiction
after forgetting local sharp assumptions. It still checks the original
guard, term and coverage certificates.

### Empty elimination under locks

A plain contradiction before the lock persists under
[opposite](absurd-op.rzk), [flat](absurd-flat.rzk) and
[sharp](absurd-sharp.rzk). A *sharp* contradiction needs an
appropriate lock. Compare [sharp then flat](absurd-sharp-sharp-flat.rzk)
with [flat then sharp](absurd-sharp-flat.rzk). A sharp assumption
[introduced inside the lock](absurd-local.rzk) is still hidden.

[ModalBottom.lean](../full-verify/ModalBottom.lean) checks a separate
elimination judgment for a supplied target. The target and its
telescope must pass the usual scope, formation and height checks.
Either conjunct can supply a contradiction. For a disjunction,
[both cases must close](absurd-clash.rzk). A [live alternative](absurd-either.rzk)
prevents elimination. Structural search recognizes bottom and direct
endpoint clashes in either interval. It does not combine hypotheses
into new equations.

The pointwise contradiction theorem uses the distinct endpoints of
a mixed interval model. The Boolean probe theorem requires a nonempty
probe because an endpoint comparison holds vacuously on the empty
probe. This fragment provides no unrestricted term of the target
type or interpretation of the modal term layer.

The order of conjuncts exposes a difference between the pins. With
[hidden bottom first](absurd-hidden-first.rzk), release `fbd8b267`
stops at that inaccessible assumption and drops the visible endpoint
clash. It rejects `recBOT`. Postfix `575d5954` checks accessibility
before stopping in `Eval.simplifyLHSwithDisjunctions`. It accepts,
as does the Lean rule. With [the clash first](absurd-hidden-last.rzk)
both pins accept. With [only hidden bottom](absurd-hidden-only.rzk)
both reject.

### Unit, ordinary Σ and function conversion inside locks

The [Lean controls](../full-verify/ModalPairEta.lean) distinguish
one head comparison from an explicit η trace. The latter permits
[contracting a Unit term](repack-unit.rzk) or
[reconstructing a pair](repack-same.rzk) from its projections.
Both projections must come from the same term, even if the
[mixed pair](repack-mixed-second.rzk) has the right type.
A [dependent fiber](repack-dependent.rzk) is checked at the
first projection. A [hidden pair](repack-hidden.rzk) or
[hidden Unit term](repack-unit-hidden.rzk) remains inaccessible.

Admissible substitution preserves the typed equations. Replaying
the bounded trace also audits the substituted expressions. An
argument erased by contraction can still exceed the height limit.
Only identity-mode Σ binders support these projections.

[Function η](../full-verify/ModalPiEta.lean) checks that the original
function is lifted under a fresh binder and applied to that binder.
Both pins accept [a dependent result](repack-pi-dependent.rzk) and
[an opposite parameter](repack-pi-op.rzk). Changing the
[parameter mode](repack-pi-mode.rzk), [function](repack-pi-wrong.rzk)
or [argument](repack-pi-constant.rzk) fails the corresponding check.

### Different terms at the two endpoints

[An opposite lock](discrete-op.rzk) still allows a flat interval
coordinate to choose between two different flat terms. The same
holds for [the other interval](discrete-aux.rzk) and
[reversed endpoints](discrete-reverse.rzk). Ordinary accessible
coordinates of [directed](discrete-plain.rzk) and
[auxiliary](discrete-plain-aux.rzk) sorts fail coverage. A
[hidden value](discrete-hidden-left.rzk) fails accessibility.
Choosing [the same endpoint twice](discrete-same-end.rzk) or
[another coordinate](discrete-other-slot.rzk) can make the arms
overlap. Both pins reject distinct variables on that overlap.

The [Lean rule](../full-verify/ModalDiscrete.lean) takes a flat
slot and an endpoint order. It constructs the two faces from that
slot, with no extra premise. Both arms must have the same type
in the locked context. Every nonempty probe satisfying the vertex
conditions selects exactly one arm. Each arm has a singleton witness.
An empty probe satisfies both endpoint comparisons, so uniqueness
requires nonemptiness. The unrestricted guard checker is unchanged.

### Second projection at a common type

Given a pair `(x, b)` in a family `P`, the second projection
synthesizes `P (first (x, b))`. The field has type `P x`.
[ModalTransport.lean](../full-verify/ModalTransport.lean) checks
the equation after an explicit comparison of those two fibers.
The computation rule fixes the right endpoint to the stored field.
Converting the type of an existing equation preserves both endpoints.
See the [stored](fiber-stored.rzk) and [projected](fiber-projected.rzk)
types, and the [reversed equation](fiber-reverse.rzk).

Replacing the field by [another value in the same fiber](fiber-wrong-value.rzk)
fails at reflexivity. Using [the wrong fiber](fiber-wrong-target.rzk)
fails when checking the endpoint. Ordered replay checks the actual
lock and audits all intermediate expressions for transitivity and
type conversion. Raw comparison still requires exact synthesized types.

### Earlier ordinary definitions in a locked context

The [open reflexivity definition](named-flat.rzk) has two parameters.
The second parameter depends on the first. An instance can use
[a boxed type and value](named-specialize-box.rzk), but changing
[one endpoint](named-specialize-wrong.rzk) fails. The
[unused parameter](named-unused.rzk) also needs an
[accessible argument](named-unused-hidden.rzk). In
[named-hidden.rzk](named-hidden.rzk) the declared result itself
already refers to an inaccessible term.

[Named.lean](../full-verify/Named.lean) starts with a supplied open
definition in an ordinary declaration history. Projecting the annotated
source back to the ordinary syntax checks its exact judgment, including
the parameter telescope. Lookup checks its qualified key, finite
valuation and height. Before substitution, the checker also types
the original annotations omitted by projection.

Argument types are instantiated in dependency order under the actual
lock. The proof constructs an admissible substitution and derives
the specialized typing. Ordered replay records every lookup,
including repeated uses. The height audit covers the instantiated
term under the lock. Introducing the outer box additionally requires
its classifier to be available. Source generalization, arbitrary
section elaboration and implicit conversion of arguments remain open.
