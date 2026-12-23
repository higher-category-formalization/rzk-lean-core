# Native covariant Yoneda evaluation

**Experimental test, not integrated.** This directory gives a native simplicial proof for the concrete evaluation requested in [Hub #706](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/706). No file imports Rzk, a source interpreter, `FrozenYoneda`, or a newer Shared overlay. The result is about the specified analytic model; it is not a translation theorem about any syntax.

**For the now-checked source-shaped evaluation, transport inverse and coefficient naturality:** [review map and full isolated replay order](REVIEW-706.md).

## Statement and direction

For a Reedy left fibration `p : E ⟶ X` of bisimplicial sets and a vertex `a` of `X`, the existing Shared evaluation
`Map_/X(X_(a/),E) ⟶ Fiber(p,a)` has the right lifting property against **all simplicial monomorphisms** (`NativeYoneda.evaluation_rlp`). This concerns the evaluation function on the nose; no substitute representing map is chosen.

For another vertex `b`, `NativeYoneda.representableFiberIso` strictly identifies the fiber of `X_(b/) ⟶ X` over `a` with `orderedMappingSpace X b a`. If `X` is Segal, the exhibited `NativeYoneda.representableEvaluation` therefore compares maps **from** the representable at `a` **to** that at `b` with arrows **from** `b` **to** `a`. It lifts against all monomorphisms (`representableEvaluation_rlp`), and its image in the Kan homotopy category is invertible (`representableEvaluation_spaces`).

The endpoint calculation uses the identity of the original slice evaluation, not an externally chosen point (`NativeYoneda.QIN.identity`). On the walking arrow the forward represented family exists but its reversal does not (`NativeYoneda.QIN.Walking.good/reject`). No global enriched Yoneda functor, synthetic composition, or whole-project integration is claimed.

## Proof map

1. **NativeYonedaA.lean:** read the distinguished degeneracy and the actual slice family, then build the relative domain as a pushout and show its inclusion is monic.
2. **NativeYonedaB.lean:** construct the horizontal contraction on the representable, with the identity point fixed; build the relative cylinder retract.
3. **NativeYonedaC.lean:** transfer lifting through horn, Reedy, and pushout-product comparisons.
4. **NativeYoneda.lean:** specialize the uncurried family at the actual identity, glue, and unpack the resulting diagonal lift. Then specialize to representables and prove the direction/identity controls. The named public entry points and axiom checks are at the end.

## Replay in isolation

Target Shared: [`db44b88b44d9e2020a6b55a57e3ff26b874a93ab`](https://github.com/higher-category-formalization/lean-formalizations/commit/db44b88b44d9e2020a6b55a57e3ff26b874a93ab); mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; Lean 4.35.0. No Core code is in these imports. Copy just the native source files to a fresh directory and run from an already built Shared checkout at the indicated pin:

```sh
# Set SRC to the absolute path to this directory, then:
set -e
out=$(mktemp -d)
cp "$SRC"/NativeYoneda*.lean "$out"/
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  for n in NativeYonedaA NativeYonedaB NativeYonedaC NativeYoneda NativeYonedaInverse NativeYonedaPointed NativeYonedaColumns NativeYonedaVerticalZero NativeYonedaRowSection NativeYonedaVerticalRows NativeYonedaReedy NativeYonedaFatEvaluation; do
    lean -j1 -DwarningAsError=true -o "$n.olean" "$n.lean"
  done
' sh "$out"
```

Native isolated replay passed at 13:00:47 JST on 2026-12-23; the seven axiom checks at the end printed only `propext`, `Classical.choice`, and `Quot.sound`. No optional `InitialVertexPullback` overlay was present on the compile search path. The run used warmed Shared oleans rather than rebuilding Shared from scratch: all 179 transitively reached Shared Lean source blobs matched the git tree of `4fbf56bedba4c3ba71f35a710499d21a31347a10`, and none is changed on the complete [comparison from pinned Shared](https://github.com/higher-category-formalization/lean-formalizations/compare/db44b88b44d9e2020a6b55a57e3ff26b874a93ab...4fbf56bedba4c3ba71f35a710499d21a31347a10). An independent replay and integration review are separate gates.

## The space of inverse choices

`NativeYonedaInverse.lean` builds the strict section space of the *actual* evaluation over the identity of its target fiber, using Shared's `sectionSpace`. Its test families are lifts on the entire fiber times the simplicial parameter. Any such family extends from any subcomplex of parameters. Equivalently the entire space of strict right inverse choices is trivial Kan over the point, and its image is contractible in Ho(Spaces). Any supplied strict section admits the other triangle by a coherent homotopy over the same target fiber. This does not say that the strict choices are literally equal: a control with the walking isomorphism over a point supplies two distinct strict vertices despite the contractibility result. Working with choices in this way does not identify a particular synthetic syntax-level inverse.

Verified separately 2026-12-23 13:04:59 JST with the same isolated native import set plus `TriangleSectionFamilies`; all 180 transitive Shared source blobs match the frozen target by the comparison above. Seven additional axiom checks report only the three listed axioms.

## Comparison with fixed-source arrows

`NativeYonedaPointed.lean` takes the mate of the point fat-join comparison. It compares the ordinary underobject with the fixed-source-arrow object over the very same base. The identity vertex goes to the independently specified constant-cylinder identity. For every family and in every simplicial parameter, restriction along this comparison commutes with evaluation at these marked vertices: `Pointed.evaluation_square` is equality of maps into the actual strict fiber, without a fibrancy assumption. In particular `fatEvaluation` is defined using the original vertical slice point, not as the composite whose equality is to be proved.

`NativeYonedaColumns.lean` identifies that comparison with Shared's pointed comparison, proves monicity, and proves that for a Segal space it is a categorical equivalence on every **horizontal** simplicial column. These assertions do not assert a vertical Reedy equivalence, invertibility of the restriction map, a syntactic transfer, or resolution of #706.

Isolated warning-fatal checks passed on 2026-12-23 at 13:09:52 and 13:11:20 JST respectively; twelve additional named axiom checks reported only the three axioms above. All 210 transitively reached Shared source blobs matched the frozen target by the documented comparison. This remains a targeted replay, not a fresh build of the entire pinned dependency graph.

## The vertical direction: all rows for a complete Segal base

The earlier horizontal-column statement alone does not imply a vertical result. Three further isolated modules prove it:

* `NativeYonedaVerticalZero`: the whole degree-zero vertical row of the actual comparison is an isomorphism, for every pointed base, without any fibrancy assumption.
* `NativeYonedaRowSection`: Shared's split fat-to-ordinary join comparison has a section under the apex at every standard degree. It gives a strict retraction of each entire vertical row, natural in its vertical parameter. This degreewise choice is not assumed to commute with horizontal operators. The join section is a categorical anodyne monomorphism. In a **complete Segal space**, its horizontal restriction has RLP against every vertical monomorphism.
* `NativeYonedaVerticalRows`: the chosen pointed row retraction is the actual pullback of that restriction, not a substitute with the same source/target types. Consequently it also lifts against all monos. Its specified section is the actual ordinary-to-fixed-source comparison. `vertical_rows_categorical` and `vertical_rows_spaces` show each vertical row is a categorical equivalence and becomes invertible in Ho(Spaces). `row_coherent_triangle` provides a coherent inverse triangle over the retraction.

Verification on 2026-12-23: isolated Lean 4.35.0, warnings fatal, at 13:14:43, 13:16:48, and 13:18:58 JST, respectively. The twelve new axiom checks use only the three axioms listed above. The now 263 reached Shared source blobs all match the unchanged frozen pin under the documented audit. Still no full rebuild or integration. In particular these experiments do **not** on their own certify a comparison of derived section spaces, a global Reedy trivial cofibration on the chosen model, transport of the entire source theorem, or resolution of #706.

## Evaluation on the actual fixed-source-arrow representation

`NativeYonedaReedy.lean` proves the required lifts against a Reedy fibration with Reedy-fibrant target, also after taking the pushout-product of the pointed comparison with any vertical parameter monomorphism. It uses the pinned categorical-anodyne relative-latching theorem, proves the relative matching targets are Kan, and compares the evaluated pushout functor first. No assumption that degreewise inverse choices assemble horizontally is used.

`NativeYonedaFatEvaluation.lean` turns that lifting proof into a relative statement about the **actual** map of strict vertical slice mapping spaces: for a complete Segal base and Reedy fibration over it, precomposition along the marked ordinary-to-fixed-source comparison is a trivial Kan fibration (`Pointed.restrict_rlp`). For a **Reedy left fibration**, `Pointed.fatEvaluation_rlp` and `Pointed.fatEvaluation_spaces` identify evaluation of a fixed-source-arrow family at its independently specified constant cylinder as a trivial Kan fibration and an isomorphism in Ho(Spaces). `fatEvaluation_coherent` gives a strict inverse triangle and a coherent other triangle over the same target; `fatInverseChoices_rlp` proves extension for the entire space of strict inverse choices. This recovers the analytic part of the #706/§9 proposed comparison without assuming that a fiberwise or objectwise equivalence commutes with evaluation.

Latest isolated warning-fatal Lean checks: 2026-12-23 13:22:17 and 13:23:12 JST; eight additional standard-only axiom reports. All 263 transitively reached Shared source blobs match db44b88; the check used warmed artifacts and did not rebuild the full dependency graph. These are the two concrete analytic models under the stated hypotheses. The source interpretation of Π/hom, #2309/#1795 at the actual mount, fresh independent review, package build, and formal integration remain distinct. No claim of a completed source transport or closure of #706 or #2186.

## Nonzero relative 2-class test on the fixed-source evaluation itself

The isolated `NativeYonedaSphereCocycles.lean` reuses the explicit integral alternating 2-cocycle horn fillers and nonzero based relative class from [the original QHI–QHL fixture](../FrozenYoneda). `NativeYonedaSphereControl.lean` tests the **new** `Pointed.fatEvaluation`, not the old interpreted `QGZ.denote`. For the vertically discrete walking ordinal [1] and a specified Reedy left coefficient, its strict fiber retracts onto the cocycle complex. Two parameter triangles in the actual fixed-source family space agree on all vertices and edges; they are nevertheless distinct up to homotopy relative to the whole boundary, and their evaluation images remain distinct relative classes. The proof includes the CSS, covariance, and Kan hypotheses for this fixture. It does not compute absolute homotopy groups or identify dependent function syntax.

Both files independently elaborated with empty native C1 search path, no downloads, Lean 4.35.0, warning-fatal and the same 263 pinned Shared sources. Last completion: 2026-12-23 13:28:00 JST; all five checks reported only propext, Classical.choice, Quot.sound.

## Actual geometric dependent application with a moving target

`NativeYonedaArguments.lean` compares a point of the **actual fixed-source** object over a variable vertical simplicial target `b : T → X₀` with a single edge `g : T → X₁` satisfying **both** `d₁g = const(a)` and `d₀g = b`. The comparison is invertible and natural in T; b is not fixed prematurely to a global vertex. Applied at the actual marked constant cylinder, it gives `s₀(a)` for every T. With a parameterized section φ, `Arguments.applyAt` returns a coefficient over b, and `Arguments.apply_identity` verifies that its specialization at a and this edge is the first projection of the actual `φ ≫ fatEvaluation p a`. These identities require no fibrancy and do not assert a C1 source semantics. Isolated warning-fatal check 13:31:22 JST, 4 standard-only axiom reports, unchanged pins and no extra Shared imports.

## Mixed parameters and the genuine oriented interval

`NativeYonedaMixed.lean` works with **any horizontal simplicial shape L and any vertical simplicial test T**. Write W(X,L) for the horizontal weighted limit. A map T → W(Hₐ,L) over b:T → W(X,L) is naturally equivalent to a single T-family of cylinders in X of shape Δ[1] × L, whose entire initial side is constantly a and whose entire final side is b. `Mixed.ordered_pullback` is the actual pullback of the two endpoint maps along (constant a, id); `Mixed.simultaneous_restrict` proves the unrolling formula after changing T and L at once. This is not a pointwise-only equality or a general claim about syntax, marks or arbitrary mixed C1 substitution. Checked at 13:34:10 JST with three standard-only axiom reports and no change of pins.


## Ambient endpoint square

`NativeYonedaAmbient.lean` constructs the actual internal exponential by the horizontal interval J. It proves in bisimplicial sets, before any fibrancy assumption, that the native fixed-source arrow object Hₐ is the fiber at a of evaluation at the *source* of X^J. Its projection is evaluation at the other endpoint. The full square with (source,target) and (constant a, id) is a pullback, hence the identification works on arbitrary bisimplicial test objects, not just rectangles. Checked 2026-12-23 13:40:36 JST in Lean 4.35.0, warnings fatal; all five printed axiom sets consisted only of propext, Classical.choice and Quot.sound. The audited transitive native experiment closure is now 264 Shared modules with exact mounted source blobs. No global interpretation of mRsk syntax or source transport, clean parent build, review or integration is implied.

## Dependent natural families on ordered arrows

`NativeYonedaFamilies.lean` starts independently with a target b:S→X, an actual arrow g:S→X^J with source constantly a and target b, and a parameter k:S→V, for **every bisimplicial test S**. Giving a value in E over each b, natural in changes of test, is equivalent to a section on Hₐ×V over X. For vertical V=V(K), this gives precisely the K-points of the existing slice mapping space. The marked identity really is the constant entire horizontal interval in X^J. Feeding that argument to the family gives exactly the existing evaluation map on every K as an equality **in the same strict fiber**, not just after forgetting its fiber condition. No fibrancy is needed for these identifications. This proves the native geometric side, **not** that a particular mRsk/C1 dependent-function judgment is interpreted this way. Six axiom reports standard-only; warnings fatal 13:43:54 JST.

`NativeYonedaFamilyExtension.lean` proves that reparameterizing the specified dependent assignment literally agrees with precomposing the representing map, and that identity evaluation commutes with this operation. If X is complete Segal, p is Reedy-left, K→L is any vertical mono, a natural family F over K and any extension y over L of its value on the identity are given, there exists a natural family over L *whose restriction is F and whose identity value is exactly y*. This is a relative result with prescribed boundary, not a vertex-only surjectivity assertion. Three standard-only axiom reports; warning-fatal 13:45:19 JST.

## Unbased 2-sphere test

`NativeYonedaAbsoluteSphere.lean` strengthens the relative triangle control without assuming that a relative class survives forgetting its boundary condition. The sphere is the actual pushout Δ[2] ⨿_{∂Δ[2]} Δ[0]. Free homotopies of maps from this sphere to the explicit alternating-cocycle object have constant collapsed-point cylinder, since that object has just one 0-simplex and one 1-simplex. The integral invariant on disk representatives therefore distinguishes two **absolute** simplicial homotopy classes of sphere maps. On the true walking-arrow section space there are two components of the unbased mapping space from this sphere that still differ after the named evaluation, in Mathlib's π₀ of the actual exponentials. This is not a calculation of the full π₂ group, and unlike the distinction between relative disks it persists without a based constraint on homotopies. Last replay: 13:49:16 JST, Lean 4.35 warning-fatal, four standard-only axiom reports, same pins.

### The fat representable is actually Reedy-left

`NativeYonedaFatFibration.lean` identifies the ordered endpoint map out of the horizontal arrow object as restriction along the two-point boundary, up to an explicit isomorphism. The Reedy Leibniz cotensor and the ambient ordered-endpoint pullback imply that the target projection from actual fixed-source arrows is Reedy fibrant over any Reedy fibrant base. `NativeYonedaFatLeft.lean` proves it is Reedy-left over a complete Segal base, not just levelwise equivalent to a representable. In the comparison with the join representable, the zero-row isomorphism identifies the *relative* initial-vertex targets; categorical equivalence of the source rows and the Kan lifting property upgrade every relative comparison to a trivial fibration. Thus the geometric arrow object H_b itself may be used as the coefficient for identity evaluation on H_a, on all vertical tests. No change of pins, compiler construction, integration, or general composition coherence is claimed.

### Mapping spaces between geometric representables

`NativeYonedaRepresentables.lean` composes identity evaluation on maps H_a → H_b over X with an explicit isomorphism of its actual strict fiber with the repository's ordered mapping space from b to a (not a to b). The resulting map lifts against all simplicial monomorphisms in a complete Segal space. It takes the identity family to the literal horizontal degeneracy, and the walking arrow has no point of the mapping family in the wrong direction. This gives mapping-space full faithfulness for the displayed pairwise comparison, not a coherently constructed embedding functor or an mRsk semantic proof.

### Pointed change of the entire base

`NativeYonedaBaseChange.lean` pulls a dependent family back along an arbitrary pointed map f:X→Y, with the coefficient pulled back in bisimplicial sets. The original ordered argument and the marked constant horizontal interval are computed on all tests; actual evaluation at the mark commutes with this restriction. `NativeYonedaRestriction.lean` constructs the corresponding simplicial map of derived section spaces, shows the comparison of strict fibers is an isomorphism, and proves the restriction is a categorical equivalence for complete Segal bases and a Reedy-left coefficient over Y. We do not assert the arbitrary map f itself is an equivalence or that the induced restriction is always a trivial fibration. Same unchanged pins and small file checks only.

### Staged Π application vs native maps

`YonedaStaged.lean` is the exact standalone Std companion from [the independent staged Π handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/706#issuecomment-7979942073), SHA-256 `014e59f6c074e01a2ea19eceaf151e02084920c9f80149b5771bace68025c3f9`; it is included unchanged for reproducible imports. `NativeYonedaStages.lean` identifies its pair-of-ordinal presheaf tests, including both-variable restriction and all natural maps, with those of native bisimplicial sets; `NativeYonedaStageRealization.lean` goes back from an arbitrary such presheaf, with explicit recovery maps and inverse identities. `NativeYonedaStagedPi.lean` interprets its nested dependent function over the *native* Hₐ→X as the actual vertical slice mapping family at K. Both restrictions in an application may be non-identity: the direct two-stage value equals the native section at the pulled-back K-simplex and supplied arrow. This does not yet identify the independently represented staged interval family with Hₐ or turn a checked Rzk theorem into a general mRsk soundness theorem.

### Identifying the independently defined directed interval and staged evaluation

`NativeYonedaStageCylinder.lean` identifies maps from any bisimplicial test into the independent `HCF.YonPi.family` with actual maps from its horizontal interval cylinder into X whose first face is fixed. `NativeYonedaStageArrows.lean` identifies this family with the native Hₐ, preserving its target on all tests and its marked ordered identity (the whole constant cylinder). `NativeYonedaStagedEvaluation.lean` now uses the **original** staged `target`, `Ordered`, nested Π and two-argument `evid`. It identifies their sections with the native mapping family, computes both applications on two successive restrictions, and proves the staged evaluation as a map into the strict fiber is native evaluation on every simplicial parameter K. This is a direct comparison of the two explicit interpretations, not a general evaluator or a clean full Bridge build. Same unchanged pins.

`NativeYonedaStagedTransport.lean` proves strict reindexing of the original two-stage Π in a vertical parameter, independent of the mapping-space comparison. Its universal evaluation is exactly the named geometric map; over a complete Segal X and Reedy-left coefficient, it has the RLP against all vertical simplicial monomorphisms and is an isomorphism in the Kan homotopy category. Given a family on K and prescribed identity value on L agreeing on K↪L, the theorem constructs an original staged family on L with both restrictions **equal** to the given data. No general syntax-checker or promotion claim.

### Why this inverse computes transport, including comparison to independent lifts

In `NativeYonedaLiftedTransport.lean` take the initial segment of an ordered test arrow v up to stage i by s ↦ v(min(i,s)). Its initial face is the marked identity, terminal face v, and projected value v(i); these identities and restriction are checked for arbitrary two-ordinal tests. Applying a staged family gives a genuine lift over v. The family chosen as inverse to evaluation has initial point the **given fiber simplex**, not just some equivalent point; the right triangle is strict and the left triangle is a coherent homotopy over the same evaluation. `NativeYonedaTransportCylinder.lean` assembles these into an actual bisimplicial cylinder lift for any test T, with its projection, given beginning and family-computed endpoint. `NativeYonedaIndependentTransport.lean` compares, on every vertical K, **any other actual lift** of the same horizontal arrow family from the same chosen starting value. The two are coherently homotopic fixing that initial value and entire base arrow, because the weighted Δ[1] initial-face comparison is trivial Kan for Reedy-left p. The entire lift-choice space is contractible; literal equality of arbitrary choices is not asserted. The inverse construction needs the complete Segal base hypothesis; comparison of lifts with equal initial/base data uses only the Reedy-left condition. No main/pin changes or full-build claim.

### What remains true with no hypothesis on X?

A new direct proof eliminates Reedy fibrancy, the Segal condition and completeness **on the base** from the evaluation, relative-family, transport-inverse, and coefficient-naturality statements. The coefficient `p:E→X` must still satisfy `IsReedyLeftFibration p`. This is not a theorem that the projection of the fixed-source arrow object is covariant over every base.

* `NativeYonedaPrefixContraction.lean`: shorten a directed arrow g to s ↦ g(min(i,s)). At i=0 this is the full marked constant arrow, at i=1 it is g; the marking stays fixed for all i. In the arrow category, the marking is a retract of its pushout-product with the **initial**, not the final, endpoint.
* `NativeYonedaPrefixLifting.lean`: tensor the retract with the prescribed vertical monomorphism, using the pushout-product associator. Relative initial-endpoint lifting against the given coefficient gives the required extension over X.
* `NativeYonedaAnyBase.lean`: `relative_any` returns the *given* boundary family and *given* new fiber value, not freely chosen replacements. `evaluation_any` and `fat_any` give the all-monos lifting property of the literal comparison, and `transport_inverse_any` gives both triangles and a lifted directed arrow with prescribed input and terminal value. `NativeYonedaAnyNaturality.lean` compares independent inverse choices over the actual coefficient-on-fibers map without a base hypothesis. Do not transfer the old CSS-dependent representable-covariance assertion to arbitrary X.

### Hypothesis counterexample: the walking composable pair without its composite

For `X = verticallyDiscrete Λ[2,1]`, the first two edges 0→1 and 1→2 exist, but no 0→2 does. On the actual ordered-interval object H₀, `NoComposite.first` therefore gives a point over 1, while `missing` excludes any point over 2. The verified transport consequence `propagate` forces any Reedy-left coefficient with a point over 1 to admit a point over 2. Thus H₀→X is not Reedy-left (`not_left`); even the named eval for `Map_X(H₁,H₀) → (H₀)₁` can fail on connected components without this coefficient hypothesis. The target has a vertex, and any global family in the source would have to take the actual 1→2 argument to a nonexistent point over 2. This does not refute the arbitrary-base theorem *with* a Reedy-left coefficient.

### Ordinary join versus actual staged families

`restrictMap` is precomposition by the explicit ordinary-to-fat comparison, not a chosen identification of abstract homotopy types. For arbitrary X, `RestrictAny.fibration` proves it is a Kan fibration for any Reedy-fibrant **map** p; `RestrictAny.rlp` strengthens this to a trivial Kan fibration for Reedy-left p. `extend_model` realizes the operational consequence: an ordinary-join family G on L agrees with a given literal nested-Π family on K⊆L; there exists a literal family on L restricting to that exact boundary and representing exactly G after precomposition, even before taking homotopy classes. The identity value is the same specified point in the strict fiber. `inverse` identifies both coherent triangles over evaluation, and the reusable `VerticalSM7.cotensor` proves the vertical anodyne Leibniz cotensor for arbitrary Reedy-fibrant maps. For merely Segal X, `paired_rlp` uses the literal staged Hₐ source with the **ordinary-join covariant coefficient** U_b, taking values in the ordered mapping space b→a; this does not assert fat H_b is Reedy-left for a noncomplete base.

### Strict ordinary nerves: no completeness, no loss of isotropy

`ordinary_nerve_iso C a` proves the actual comparison from the join slice Uₐ into the fixed-source arrow object Hₐ is an isomorphism over the vertically discrete nerve of any small category C. The original `compare_over` and marked-identity lemmas continue to specify the projection and point. A vertex-stationary homotopy with target N(C) gives **equal simplicial maps**, not merely homotopic ones: the prism Δ[n]×Δ[1] is the nerve of the ordinary rectangle; the vertical restrictions are identity functors on fixed objects; naturality forces the two horizontal chains to be equal even with parallel arrows and nontrivial automorphisms. This makes the point-join section a strict inverse after mapping into N(C). We also verify from first principles that the vertically discrete simplicial space of any strict Segal simplicial set is Segal (inner horn fillers exist and are unique). Hence the actual H_b projection over N(C) is Reedy-left and `Staged.Ordinary.actual` evaluates actual Hₐ→H_b families at the named identity with the full trivial-Kan lifting property. As a sharp control, `walking_not_complete` proves the vertically discrete walking isomorphism is **not** Rezk-complete: identity and constant-at-source have the same source but admit no vertical edge between them. No full-checker or global build claim.

### Strictly discrete coefficients and the classical specialization

If the vertical restriction maps of the total space are actual isomorphisms, an edge-parametrized dependent family over a fixed base is stationary, even with arbitrary generalized parameters. For a Reedy-left p, the actual identity-evaluation map is then a simplicial **isomorphism**: two literal nested Π terms with identical generalized values coincide. In particular the actual mapping object from Hₐ to H_b over the vertically discrete nerve of any small ordinary category C is canonically isomorphic to the constant simplicial Hom-set C(b,a). The same universal evaluation induces this isomorphism, takes the identity natural family to the identity arrow, and distinguishes the elements st and ts in the one-object category of permutations on three letters. The last test does not assert compatibility with composition of families. Strict local constancy is stronger than homotopy 0-truncation.

### Strict evaluation with relative simplex uniqueness

For every horizontal row, suppose vertical simplices of E are determined by the pair (initial vertex, image in X). This does not assume vertically constant E, and does not follow just from a homotopically discrete fiber. A cylinder over a fixed base then has equal endpoints. Thus for any Reedy-left p satisfying that condition, native identity evaluation is a simplicial isomorphism at every a, even when X varies vertically. For a coefficient map into such q, any two chosen right-inverse sections commute strictly under the induced square; no rigidity of the source is needed. The identity on the horizontally constant walking isomorphism verifies a strict separation from absolute vertical local constancy.

### Actual composition in the ordinary nerve

For a small ordinary category C, in its simplicial nerve let F:Hₐ→H_b be any map of the fixed-source arrow objects over N(C). Write v(F):b→a for its value on the literal constant cylinder representing idₐ. Applying F to the canonical prefix of g:a→z yields a commuting square in the nerve; the two 2-simplices sharing its diagonal force F(g)=v(F)≫g. Consequently v(F≫G)=v(G)≫v(F), also for the actual bisimplicial maps over the vertically discrete nerve in **each** vertical column. This is not composition imposed via an isomorphism, nor a composition theorem for arbitrary Reedy-left coefficients. The proof does not require isomorphism-only edges. No full source-checker proof, integration, or change of dependency pins is claimed.
