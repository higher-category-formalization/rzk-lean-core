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
  General modal tope entailment remains Hub #702.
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

## Reproduction

Run `lake --wfail build`, then
`lake env lean -DwarningAsError=true tests/modal/Locks.lean`.
Run `rzk typecheck` separately on each fixture. The eight positive
commands include dependent induction and both computation witnesses.
`trapped.rzk` and `order.rzk` should fail at variable access and
`binder.rzk` should fail on the changed function domain mode.
