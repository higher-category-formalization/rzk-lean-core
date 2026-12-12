# Two intervals

[MixedInterval](../../RzkCore/LatticeInterval.lean) extends the interval
fragment of the cube and tope checkers with a separate syntax for
resolved mixed terms. It follows Rzk 0.11.4 at
`fbd8b2676c1aeabdad4ec3fc4df8b0948218584a`,
`docs/docs/en/reference/cube-layer.rzk.md` lines 11–28 and the
[Hub #667 comparison](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/667#issuecomment-7641101513).
The earlier `Cube.interval` always denotes directed `2`.

## Checked rules

* A slot is either directed `2` or auxiliary `𝕀`. Both sorts have 0, 1,
  meet and join. Each operation has two operands of the same sort.
  Include directed terms with `incl` before a mixed operation or comparison.
  Thus `i ≡ 0₂` with auxiliary i compares i to `incl 0₂`. Equality after
  sorting is symmetric. The pinned source elaborator can reject the
  reversed spelling. Reverse inclusion is unavailable.
* `verify` checks every face (an inequality), both operands of the goal
  and the certificate. For inequalities, erase sorts and inclusions to
  polynomials in the ambient lattice after checking. Each cut introduces
  a scoped polynomial there. Available steps are face lookup, reflexivity,
  bottom, top, transitivity, both meet projections and both join injections
  with continuation, greatest lower bound, least upper bound, and expansion
  of meet over join. Equality requires both inequalities. This covers
  absorption, commutativity, idempotence, associativity, unit, bound and
  distributive laws by composing order proofs. The inclusion preserves
  both bounds, both operations and order. The checker verifies submitted
  proofs and makes no completeness claim.
* Ordered cover is a distinct goal checked on the original directed terms.
  The erased polynomials cannot establish a cover. `directed_replay` embeds
  the shared directed variable and endpoint case into `verifyTopeCert`.
  It preserves positions by mapping unused auxiliary slots to unit.
  Mixed products, full tope connectives, modal changes of context and
  source elaboration are outside this interface. See Hub #702, #705 and
  #708 for further integration.

## Interpretation and tests

`Model` specifies a nontrivial bounded distributive lattice with a totally
ordered sublattice containing both bounds. The embedding is presented as
subtype inclusion. `verify_sound` proves validity in every such valuation.
`Entails.subst` reindexes both faces and the goal using checked substitutions.
It transports the judgment. A cut certificate can require a new polynomial
after substitution. The Boolean square with its diagonal sublattice
separates unrestricted auxiliary totality. This pointwise model leaves
naturality in a concrete interpretation, tininess and the modal axioms open.

Run `lake --wfail build` and
`lake env lean -DwarningAsError=true tests/lattice/Intervals.lean`.
Run `rzk typecheck` on each fixture separately. `positive.rzk` and
`../tope/directed-cover.rzk` must succeed. `reverse.rzk` must fail
to unify the interval sorts and `../tope/lattice-cover-rejected.rzk`
must fail entailment.
