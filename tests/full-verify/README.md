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

## Finite modal commands

```sh
lake env lean -DwarningAsError=true tests/full-verify/Locked.lean
```

`Locked.run` checks the ordinary prefix without external assumptions.
It uses its names to check freshness of generated point declarations.
Those blocks are available to later modal matches by position and exact
qualified identity. Installation freezes the identity annotation for
each ordinary field. In the corrected profile, recursive points have only
ordinary eliminators. Nonrecursive points add opposite and flat, with
sharp precisely for one constructor. The names follow Decl.hs 1124–1135
and Decl/Data.hs 174–182 at 575d5954. Three paired local Rzk fixtures
check the two sharp-name collisions and an unrelated name. The mode, arity, motive, coverage and recursion
checks belong to the use site. An ordinary recursive declaration can
therefore succeed before a flat match fails at the recursion check.

The second result lists each generated family lookup in command order,
including repetitions. A use selects the full generated constructor
telescope of that family. No command treats an ordinary declaration as
a modal constant or exports a modal derivation as an ordinary axiom.
Ordinary dependencies and bounds remain those of the ordinary history.

For [modal](../modal/) terms with literal natural levels, every checked
occurrence has a synthesized type whose levels fit the supplied height.
A bare
universe can serve as the highest available classifier. For every other
inferred type, `Safe.formation` supplies a typing derivation at an
available classifier. This additional synthesis check is conservative
when the ambient lock hides data needed to reconstruct a type.
The audit traverses the actual lock and binder contexts, generated
methods, branches and both endpoints of a comparison. The tests include
a discarded argument that needs height three for a result in Unit.
The audit repeats synthesis on nested terms. Its cost can be quadratic
even before accounting for substitution.

Term telescopes, face premises and any listed local boundary equations
are explicit hypotheses. Coverage and overlap use the same supplied
lock. The examples isolate invalid sharp distribution at the coverage
and overlap checks, with controls at a stronger premise or changed lock.
The latter does not move an equation to a new stage.

The [path](../paths/), [shape](../realization/), ordinary
[pattern](../patterns/) and full [mixed interval](../lattice/) judgments
still require integration. The commands check generated point methods
and conditional splits. General mixed term formation, cross-fragment
conversion and arbitrary lists of boundaries remain open in #705.
Source elaboration, upstream implementation verification and model
soundness are separate obligations.

## Mixed interval atoms in a local split

```sh
lake env lean -DwarningAsError=true tests/full-verify/Mixed.lean
```

`Mixed.verify` takes a resolved local split and the same explicit
hypotheses as `Locked.splitAt`. Its ordered coordinates are directed
or auxiliary. Meet, join, both endpoints and directed inclusion use the
[interval rules](../lattice/README.md) at Rzk 0.11.4. The lock and
uniformity conventions are those of [the corrected modal checks](../modal/README.md)
at 575d5954. Terms are already oriented at the local stage. There is no
implicit reindexing of an outer assumption across a lock.

For a comparison, the operands must be accessible in the source context.
Then the translation tests the comparison at every Boolean row of the
probe. The internal sharp guard implements the universal row test.
It cannot grant access to an otherwise hidden coordinate. A disjunction
between formulas needs a single alternative valid on the entire probe.
This distinction persists for arm domains and local equations on overlaps.
The two-row example refutes every possible certificate for splitting a
join equality into a uniform choice between the two operand equalities.

`Mixed.certified` specializes an accepted lattice inequality or equality
to the row model. Its conclusion concerns truth at those rows. Sorting
and lock access for a split are enforced separately by `Mixed.verify`.
The specialization excludes the directed cover rule. These comparisons
do not establish a concrete semantics for modal terms or completeness
of the guard solver. Arbitrary term formation across fragments, paths
and general source-level boundary elaboration remain open.

At sharp, singleton Boolean enumeration alone would make every two
auxiliary points comparable. The four sharp order and join fixtures in
the runner compare the pinned checker with the additional obligation in
`Valid.auxiliary`. If any coordinate is auxiliary, replay the same
certificates with arbitrary Boolean factors representing one vertex.
Explicit sharp at that vertex leaves the vertex unchanged. Each
comparison must hold across all its factors. Coverage, both domains and
boundary conversion still need a uniform choice. This check can reject
some valid mixed inputs because it also lets directed coordinates vary
across factors and requires the same evidence twice. The lower-level
`Locked.splitAt` proves the original row-relative judgment alone.
Use `Mixed.verify` for the combined checks.
