# Frozen dependent Yoneda evaluation: scoped checks

Experimental sources for [the evaluation transport](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/706) and [the identity/hom comparison](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2771). This branch is not a replacement pin or an integrated model. The frozen Core base is `fa7d28b79f31a23447420e94fc87be6c8e03eab0`, nested Shared is `db44b88b44d9e2020a6b55a57e3ff26b874a93ab`, and nested Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`; Lean 4.35.0. No checker rules or package configuration are changed.

| Modules | What the check establishes |
| --- | --- |
| QFE, QFF | Actual identity as a degeneracy; original non-diagonal hom extension with ordered endpoints and its analytic mapping space on arbitrary simplicial tests. |
| QFG, QFH | Source-spine application at the actual identity with value in the strict fiber of the supplied family; the stock evaluation agrees testwise. |
| QFI, QFJ | Vertical data without horizontal coherence does not supply the requisite family, even for a Reedy left fibration. |
| QFK, QFL | Strict evaluation isomorphism for a constant-horizontal product coefficient, and an actual lifted edge for each input of a coherent family. |
| QFM, QFN | Mono evaluation under initial-vertex separation; strict evaluation isomorphism when all initial-vertex squares are strict pullbacks. |
| QFO, QFP | A Reedy trivial fibration for which separation fails; a strict final-vertex inclusion over the walking arrow with genuinely differing fibers. Failure of separation is **not** failure of Yoneda. |
| QFQ | Every Reedy trivial fibration has a simplicial section of the actual evaluation, without uniqueness of initial lifts. A section by itself does not give a weak equivalence. |
| QFR | For a mono of vertical test spaces, the union of the marked point and the smaller parameter is mono inside the full tested representable. |
| QFT, QFU | Over every horizontal standard simplex at its first vertex, the actual representable projects isomorphically to it (inverse: prepend 0). The marked union is then exactly the exterior initial-vertex pushout-product, up to arrow isomorphism; every Reedy left fibration lifts against it. |
| QFSglue, QFS | A lift against the marked union gives a lift of the actual Yoneda evaluation against the corresponding vertical test. For Reedy *trivial* coefficients over any base, the evaluation therefore lifts against all monos. |
| QFV | Over Δ[n] at 0, any Reedy *left* coefficient has genuine evaluation with all-mono RLP, a strict section and a coherent deformation retraction over its fiber; in particular it is a categorical equivalence of simplicial sets. Arbitrary base/vertex with Reedy-trivial coefficient is a separate corollary. |
| QFW | At the last vertex of a standard simplex, the actual representable is a point; the actual evaluation is a *strict isomorphism for every coefficient*, with no Reedy fibration hypothesis. |
| QFX | On the literal frozen two-application source spine, prove the relative test-extension property, a normalized whole-fiber section, and categorical equivalence in the two established classes. This specializes the separately verified source comparison; it does not construct general Π semantics. |
| QFY | The literal evaluation in the two QFX cases becomes invertible in the pinned Kan homotopy category (not a separate geometric-realization comparison). |
| QFZ | For a concrete strict product coefficient, the tested fiber is the nerve of the one-object permutation group of Bool; it is Kan and a nonidentity automorphism survives in its homotopy category. Actual evaluation is strictly invertible. The strict product is not assumed Reedy left. |
| QGA | A different coefficient construction, the coherent nerve of any Kan complex over a terminal bisimplicial base, **is** Reedy left (absolute vs relative restriction, exterior initial-vertex test). Identification of the same nontrivial loop in that coefficient is not assumed here. |
| QGB | For any small groupoid C (universe 0), restriction of the ordinal-groupoid singular nerve to N(C) is a genuine simplicial isomorphism, with explicit extension of a composable chain along its groupoid completion. |
| QGC, QGD | Identify the strict fiber of a genuine coherent-nerve Reedy-left coefficient with B(Perm Bool), first over the point, then over the walking arrow at its initial vertex. Its Kan fiber has a nonidentity loop in the homotopy category, and the literal evaluation is inverted in the Kan homotopy category. This verifies a π₁ example, not a π₂ example. |
| QGE, QGF | The actual fixed-source join representable has a vertically natural extra degeneracy in every horizontal degree. Verify the augmentation, split face, every remaining face and degeneracy, and double-extra relation. |
| QGG | Explicit horizontal interval labels give endomorphisms of every full vertical row, natural in arbitrary ordinal maps. The endpoints are the identity and the fixed-source constant chart. This is not a contraction over the moving base. |
| QGH, QGI | Assemble a single horizontal interval cylinder on the actual bisimplicial representable, for every bisimplicial base. Its initial endpoint is the original marked Yoneda identity section, its terminal endpoint is the identity endomorphism, and it fixes the marked section throughout. The base is not stationary. |
| QGJ, QGK | The actual marking is an arrow retract of its horizontal initial-endpoint pushout product. After tensoring by any vertical test arrow, the marked union is a retract of its corresponding initial-endpoint pushout product. Lifts against those endpoint cells imply lifts of the original evaluation. QGU–QGV below derive this lifting for every Reedy-left coefficient. |
| QGL–QGO | Right cancellation for relative horizontal trivial fibrations under a Reedy coefficient, using the actual pullback square. Reedy-left implies all-mono lifting for rooted simplex monomorphisms, pushout gluing and both nonfinal triangle horns. |
| QGP–QGS | First-vertex lifting for every finite union of rooted simplex faces. The cone-on-horn pushout and this gluing give **all nonfinal horizontal horns** (all dimensions), without Segal or base fibrancy assumptions. |
| QGT–QGU | Each transposed relative restriction of a Reedy-left coefficient by a vertical mono is a left fibration of simplicial sets. Consequently the ambient Leibniz cotensor by a vertically discrete left-anodyne weight is Reedy trivial. |
| QGV–QGW | **All-base analytic Yoneda.** For every bisimplicial base, vertex and Reedy left fibration, the *pinned evaluation map* has RLP against every mono of simplicial parameter spaces. At the literal frozen two-application spine in its coherent representable-family environment this yields testwise extension, an isomorphism in the Kan homotopy category, a strict right inverse and a coherent homotopy for the other triangle over the fiber. This is not arbitrary dependent Π semantics, a new mRsk derivation, or a complete #706 closure. |


The modules were checked natively with warnings fatal against warmed, pinned imports; their axiom audits use only the standard Lean axioms. Independent review, whole-package default builds, general dependent Π semantics, checked mRsk proof transport, the comparison with other model conventions and integration remain separate gates.

To reproduce on an initialized checkout with the pinned imports built, run the following from the repository root. Output belongs to a temporary directory, not the tracked tree.

```sh
cd Bridge
lake env sh -eu -c '
  w=$(mktemp -d)
  export LEAN_PATH="$w:$LEAN_PATH"
  for name in QFE QFF QFG QFH QFI QFJ QFK QFL QFM QFN QFO QFP QFQ QFR QFSglue QFS QFT QFU QFV QFW QFX QFY QFZ QGA QGB QGC QGD QGE QGF QGG QGH QGI QGJ QGK QGL QGM QGN QGO QGP QGQ QGR QGS QGT QGU QGV QGW; do
    lean -DwarningAsError=true -o "$w/$name.olean" "tests/FrozenYoneda/$name.lean"
  done
'
```
