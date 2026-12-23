# Independent review: covariant Yoneda in the bisimplicial model

**Question.** Given a bisimplicial set X, a point a and a Reedy left fibration p:E→X, evaluate a dependent family on the *specified* identity of a. Which transport supplies the inverse, how do its choices vary, and is the named evaluation itself an equivalence? The code in this directory is an isolated experimental answer for this model, not a merged implementation or a general typechecker.

### What remains true with no hypothesis on X?

A new direct proof eliminates Reedy fibrancy, the Segal condition and completeness **on the base** from the evaluation, relative-family, transport-inverse, and coefficient-naturality statements. The coefficient `p:E→X` must still satisfy `IsReedyLeftFibration p`. This is not a theorem that the projection of the fixed-source arrow object is covariant over every base.

* `NativeYonedaPrefixContraction.lean`: shorten a directed arrow g to s ↦ g(min(i,s)). At i=0 this is the full marked constant arrow, at i=1 it is g; the marking stays fixed for all i. In the arrow category, the marking is a retract of its pushout-product with the **initial**, not the final, endpoint.
* `NativeYonedaPrefixLifting.lean`: tensor the retract with the prescribed vertical monomorphism, using the pushout-product associator. Relative initial-endpoint lifting against the given coefficient gives the required extension over X.
* `NativeYonedaAnyBase.lean`: `relative_any` returns the *given* boundary family and *given* new fiber value, not freely chosen replacements. `evaluation_any` and `fat_any` give the all-monos lifting property of the literal comparison, and `transport_inverse_any` gives both triangles and a lifted directed arrow with prescribed input and terminal value. `NativeYonedaAnyNaturality.lean` compares independent inverse choices over the actual coefficient-on-fibers map without a base hypothesis. Do not transfer the old CSS-dependent representable-covariance assertion to arbitrary X.


### Hypothesis counterexample: the walking composable pair without its composite

For `X = verticallyDiscrete Λ[2,1]`, the first two edges 0→1 and 1→2 exist, but no 0→2 does. On the actual ordered-interval object H₀, `NoComposite.first` therefore gives a point over 1, while `missing` excludes any point over 2. The verified transport consequence `propagate` forces any Reedy-left coefficient with a point over 1 to admit a point over 2. Thus H₀→X is not Reedy-left (`not_left`); even the named eval for `Map_X(H₁,H₀) → (H₀)₁` can fail on connected components without this coefficient hypothesis. The target has a vertex, and any global family in the source would have to take the actual 1→2 argument to a nonexistent point over 2. This does not refute the arbitrary-base theorem *with* a Reedy-left coefficient.


### Ordinary join versus actual staged families

`restrictMap` is precomposition by the explicit ordinary-to-fat comparison, not a chosen identification of abstract homotopy types. For arbitrary X, `RestrictAny.fibration` proves it is a Kan fibration for any Reedy-fibrant **map** p; `RestrictAny.rlp` strengthens this to a trivial Kan fibration for Reedy-left p. `extend_model` realizes the operational consequence: an ordinary-join family G on L agrees with a given literal nested-Π family on K⊆L; there exists a literal family on L restricting to that exact boundary and representing exactly G after precomposition, even before taking homotopy classes. The identity value is the same specified point in the strict fiber. `inverse` identifies both coherent triangles over evaluation, and the reusable `VerticalSM7.cotensor` proves the vertical anodyne Leibniz cotensor for arbitrary Reedy-fibrant maps. For merely Segal X, `paired_rlp` uses the literal staged Hₐ source with the **ordinary-join covariant coefficient** U_b, taking values in the ordered mapping space b→a; this does not assert fat H_b is Reedy-left for a noncomplete base.

## Where to start

* **Which arguments?** `staged_round` and `native_round` (namespace `NativeYoneda.Staged`) identify the staged directed interval over X with the native fixed-source Hₐ. Its projection is the *terminal* endpoint; its marking is the *entire constant horizontal interval*. The staged witness is included verbatim as `YonedaStaged.lean`. No assumed C1 semantics.
* **Which map?** `NativeYoneda.Staged.at_argument`, `source_at_mark` and `evaluated` in `NativeYonedaStagedEvaluation.lean` compute the two actual Π applications at nested restrictions and compare the resulting identity evaluation in the *same strict fiber*. The comparison works for every vertical K, not just π₀. `exact_map`, `universal_rlp` and `relative` in `NativeYonedaStagedTransport.lean` identify the universal evaluation, prove the all-mono lifting property, and extend a prescribed staged family without changing it along the boundary.
* **Why transport?** `transport_inverse` in `NativeYonedaLiftedTransport.lean` gives both triangles and represents the input by the actual simplex of the strict fiber. For each g, truncate its ordered interval to s ↦ g(min(i,s)); evaluating along that family gives a lift over g from the specified input to the inverse's output. `lift_over/lift_start/lift_finish` in `NativeYonedaTransportCylinder.lean` check this on actual bisimplicial cylinders. `compare_any` in `NativeYonedaIndependentTransport.lean` compares **another independently supplied lift**, not copies of a single chosen map. Both the starting value and projected arrow stay fixed along the homotopy; the entire lift-choice space lifts against every vertical mono.
* **What naturality?** `NativeYoneda.Staged.Coefficient.square` compares the named evaluations on the nose over any coefficient map; `inverse_naturality` compares independent inverse choices by a coherent homotopy over that map on fibers, not by strict equality. `NativeYonedaRestriction.lean` handles the different operation of change of the whole pointed base. Neither proves a coherently assembled (∞,2)-functor.
* **How to challenge this:** swap the ordered endpoints (the walking arrow rejects the reverse direction in `NativeYonedaRepresentables.lean`); restrict to a strict subcomplex with prescribed data (`relative`); test two distinct unbased sphere classes in `NativeYonedaAbsoluteSphere.lean`. The space of choices may be contractible without having literally one point.

## Scoped replay

Use the checked-out `Bridge/tests/NativeCovariantYoneda` directory as `SRC` and run the following **from** a prepared, already built `lean-formalizations` checkout at Shared `db44b88b44d9e2020a6b55a57e3ff26b874a93ab`, with mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean v4.35.0. An empty isolated output directory prevents pre-existing native-experiment oleans from hiding an ordering mistake. The ordered list is the local import closure of the staged evaluation, inverse/lift comparison, coefficient square, sphere, pairwise representables, and pointed base change. Reading files or executing the order below is not a clean build of Shared itself.

```sh
set -e
: "${SRC:?set SRC to the absolute NativeCovariantYoneda directory}"
test "$(git rev-parse HEAD)" = db44b88b44d9e2020a6b55a57e3ff26b874a93ab
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
out=$(mktemp -d)
cp "$SRC"/NativeYoneda*.lean "$SRC"/YonedaStaged.lean "$out"/
lake env sh -ec '
  case "$(lean --version)" in *"version 4.35.0"*) ;; *) exit 1 ;; esac
  cd "$1"
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  for n in \
      NativeYonedaA NativeYonedaB NativeYonedaC NativeYoneda \
      NativeYonedaPointed NativeYonedaColumns NativeYonedaVerticalZero NativeYonedaRowSection \
      NativeYonedaVerticalRows NativeYonedaReedy NativeYonedaInverse NativeYonedaFatEvaluation \
      NativeYonedaArguments NativeYonedaMixed NativeYonedaAmbient NativeYonedaFamilies \
      YonedaStaged NativeYonedaStages NativeYonedaStageRealization NativeYonedaStageCylinder \
      NativeYonedaStageArrows NativeYonedaStagedPi NativeYonedaStagedEvaluation NativeYonedaFamilyExtension \
      NativeYonedaStagedTransport NativeYonedaLiftedTransport NativeYonedaCoefficient NativeYonedaTransportCylinder \
      NativeYonedaIndependentTransport NativeYonedaSphereCocycles NativeYonedaSphereControl NativeYonedaAbsoluteSphere \
      NativeYonedaFatFibration NativeYonedaFatLeft NativeYonedaRepresentables NativeYonedaBaseChange \
      NativeYonedaRestriction NativeYonedaPrefixContraction NativeYonedaPrefixLifting \
      NativeYonedaAnyBase NativeYonedaAnyNaturality \
      NativeYonedaPropagation NativeYonedaNoComposite NativeYonedaSharpness NativeYonedaCovariantComparison \
      NativeYonedaVerticalSM7 NativeYonedaStrictComparison NativeYonedaRelativeModel \
      NativeYonedaNerveRect NativeYonedaNerveStationary NativeYonedaOrdinaryNerve NativeYonedaStrictSegal NativeYonedaOrdinaryEvaluation NativeYonedaOrdinaryBoundary \
      NativeYonedaDiscreteParameters NativeYonedaDiscreteEvaluation NativeYonedaClassicalHom NativeYonedaClassicalControl \
      NativeYonedaRelativeDiscreteness NativeYonedaRelativeStrictEvaluation NativeYonedaRelativeControl \
      NativeYonedaCompositionSquare NativeYonedaCompositionPrefix NativeYonedaCompositionAction NativeYonedaCompositionLaw NativeYonedaCompositionColumns; do
    lean -j1 -M4096 -DwarningAsError=true -o "$n.olean" "$n.lean"
  done
' sh "$out"
```

The checked source witness hash is SHA-256 `014e59f6c074e01a2ea19eceaf151e02084920c9f80149b5771bace68025c3f9`. Standard reported axioms are `propext`, `Classical.choice`, `Quot.sound`; check the actual axiom reports and source for admissions. This script is for a fresh reviewer. A series of warning-fatal file checks with warmed dependency artifacts on the author's machine does **not** establish independent review, clean parent/Bridge builds, import into the normal library, or integration. No dependency mount changes are needed.

For ordinary categorical nerves, replay the six final files as well. Challenge both claims independently: strict equality on N(C) follows from stationary vertical *arrows*, not merely equal endpoint objects; the walking-isomorphism counterexample negates Rezk completeness without negating our Segal or actual Hₐ→H_b conclusions.

For the classical control check the orientation C(b,a) and the two unequal noncommuting words. The proof checks identity; it does not by itself identify composition. Vertical local constancy means isomorphisms on *all* restriction maps.

Relative replay: challenge the pointwise initial-vertex-plus-image injection, the degenerate-base-edge calculation and the walking-isomorphism separation. No homotopy-truncation-to-literal-uniqueness principle is assumed.

### Actual composition in the ordinary nerve

For a small ordinary category C, in its simplicial nerve let F:Hₐ→H_b be any map of the fixed-source arrow objects over N(C). Write v(F):b→a for its value on the literal constant cylinder representing idₐ. Applying F to the canonical prefix of g:a→z yields a commuting square in the nerve; the two 2-simplices sharing its diagonal force F(g)=v(F)≫g. Consequently v(F≫G)=v(G)≫v(F), also for the actual bisimplicial maps over the vertically discrete nerve in **each** vertical column. This is not composition imposed via an isomorphism, nor a composition theorem for arbitrary Reedy-left coefficients. The proof does not require isomorphism-only edges. No full source-checker proof, integration, or change of dependency pins is claimed.

**Reviewer attack:** verify that the four sides in `action` use the same actual prefix and that the common diagonal in `paste` is the same simplex; then vary F and G with noncommuting values and check the order in `Columns.eval_comp`. Do not identify distinct sections of the abstract inverse without an actual uniqueness hypothesis.
