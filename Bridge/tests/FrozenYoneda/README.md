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

| QGX | Both actual spaces are Kan and evaluation is a Kan fibration. Its base change over any given family of target values still has mono-RLP. Over a single specified point the strict space of coherent extensions has an explicit coherent contraction. |
| QGY (optional exact-source overlay) | Native two-tree compatibility with [Shared #812](https://github.com/higher-category-formalization/lean-formalizations/pull/812) / Hub #2309: using the unmodified reviewed `InitialVertexPullback.lean`, its explicit initial-vertex pullback arrows in all degrees plus the original Reedy fibration imply evaluation mono-RLP and Kan homotopy equivalence for the same frozen source map. Its sole import `YonedaEvaluation.lean` is byte-identical at both revisions (blob `5f9113d555b57ac23aa8739e0c30f37a4ab04a3c`). The original Shared lock does **not** ship the additional file; this is an isolated compatibility replay, not a new pin. Set `HCF_REVIEWED_SHARED` as described below to run this optional test. |

| QGZ | The verifier accepts the original **outer** C1 lambda at its original type and context. In the same represented-family environment, its checked application's action on all test parameters defines a natural transformation of representables. Full faithfulness reconstructs a *unique* simplicial map; its beta law and equality to stock Yoneda evaluation imply all-mono lifting for this outer lambda. This is a bounded abstraction reader, not a general Pi binder interpretation, elaboration of arbitrary mRsk syntax, or synthetic proof of `isEquiv`. |


| QHA–QHB | Genuine covariance negative control: the inclusion of the source vertex in the vertically discrete walking arrow is Reedy (indeed every map of vertically discrete simplicial spaces is Reedy) but its benchmark evaluation misses a connected component. Thus Reedy fibrancy alone does not suffice. |

| QHC–QHD | The literal lambda gives a natural transformation on the entire coefficient slice over a fixed base, and a natural isomorphism after passage to the homotopy category of spaces for Reedy-left coefficients. No functorial choice of a strict section. |
| QHE–QHF | Under every pointed change of base, the actual join representable preserves its projection and marked identity. For the genuine pullback coefficient, the original lambda commutes with reindexing on every vertical test. |

| QHG–QHH | The actual strict fiber comparison is an isomorphism and pullback preserves Reedy-left coefficients. The single restriction map agrees with base substitution on every parameter and is inverted in Ho(Spaces). |

- **Higher-homotopy walking-arrow test** (independent of optional QGY): QHI defines the integral simplicial 2-cocycle coefficient; QHJ–QHK construct fillers for *every horn*, hence Kan. QHL triangulates `Δ[2] ⊗ Δ[1]` and shows evaluation on 012 descends to mathlib's relative-morphism homotopy classes and takes values 1 and 0 on explicit based spheres. QHM embeds this coefficient as a retract of the actual fiber of a Reedy left fibration over the walking arrow. QHN.detected constructs two distinct based sphere classes in the family space and proves that the **frozen lambda** sends them to distinct classes in that fiber. This tests nontrivial second homotopy, not just nondegenerate simplices or π₁. It does **not** compute the entire homotopy group, assert a full C1 model, or change any pin.

- **Same complete-Segal-space fixture throughout**: QHO employs the mounted poset-nerve comparison to prove every vertically discrete ordinal is CSS, including exactly the walking arrow in QHN, and bundles that base, the Reedy-left coefficient, the Kan fiber, and the two distinguished relative 2-spheres in `QHO.stress`.

| `QHP` | Conditional inverse comparison: a **specified simplicial** right triangle on a candidate inverse lifts to a strict section while preserving the exact projected homotopy; the candidate is the two-sided inverse in Ho(Spaces). No source transport interpretation is assumed or constructed. |
| `QHQ` | On the walking-arrow fixture, two based 2-families agree on every vertex/edge probe, yet evaluation separates their homotopy classes **relative to the full boundary**. This is not a claim about absolute homotopy. |

| `QHR` (optional #2309 overlay) | Choose the center of actual lifts `E₁ → X₁ ×[X₀] E₀` **strictly degenerate on the whole identity family**, without an assumed cleavage. Its endpoint lies over the target, and any other lift is coherently connected over the same pair. |
| `QHS`, `QHT` (same overlay) | For the literal frozen application at a moving arrow, compare its dependent output with the center's endpoint. One homotopy over the varying target on **the entire simplicial parameter of pairs (u,f)** compares normalized covariant transport to the moving-arrow component of a true coherent inverse. This is the row-zero analytic analogue of source `yon`; the Rzk parser, unrestricted C1 Π/FunExt and a strictly coherent extension of the chosen row operation are not supplied. |

| `QHU`, `QHV` (C1 only; no Shared, no Mathlib) | With `A,a,C,x,f,u,v` open, **replay** the formation of the actual two-patch extension `dhom(f,u,v)` with moving fiber `C(f(t))` and `Σ v, dhom(f,u,v)`. Forcing the wrong patch occurrence is rejected. In the context extended by genuine specialized covariance `is-contr(Σ v,dhom(f,u,v))`, the kernel types the source's `first(first witness)` at `C x`, and the accompanying dependent arrow ending in that same term. Neither an assumed endpoint nor a full synthetic equivalence proof. Rzk origins: sHoTT `76c5b0c`, `08-covariant` (blob `c9d8202d`), `07-contractible` (`c339ffb4`). |

| QHW | Core-only checked curried fixed-base source inverse `λ u x f, fst (fst (h x f u)) : C(a) → (Π x:A, hom(a,x) → C(x))`. The hypothesis is the actual pointwise contraction of dependent lifts out of `a`, not a postulated transport. Codomain reuses the mounted `YonedaEvaluation.transform` with decoded, quoted hom. The lookup, all three substitutions, and decoded-to-raw conversion are checked. This does not by itself type either inverse homotopy or establish full covariance. |

| QHX–QHZ | Core-only: based `J` gives `first-path-Σ` and the endpoint uniqueness path from actual covariance. The constant lift `t ↦ u` is typed in the moving family `C(id(a)(t))` on the whole interval, not just at the two endpoints. Specializing `h` to `a,id(a),u`, and using the concrete pair `(u,id-dhom)`, gives a C1 inhabitant of `Id(C(a), fst(fst(h a id u)), u)` (sHoTT §8 `id-arr-covariant-transport`, reduced §9 `evid-yon`). No FunExt or equality reflection assumed. This is not yet a separately certified comparison with the unreduced full application syntax, the opposite/source function-space homotopy or the full source equivalence. |

| QIA | Closes the raw-application gap in the preceding row. `checkedHomotopy` gives **one checked C1 lambda** over `u:C(a)` with type `Id(C(a), evid (yon u), u)` whose left endpoint is precisely the unreduced mounted evaluation applied to QHW's source inverse. It uses four checked ordinary β steps with explicit variable substitutions, endpoint conversion and QHZ's internal path. Only fixed-base covariance is needed here; no FunExt and no other triangle. |

| QIB | Reindex the preceding witness to the actual §8 global covariance declaration `Π(x,y:A)(f:hom x y)(u:C x), isContr(Σ v:C y, dhom ... u v)`. The original a is replaced by the bound x in the type, then the actual partial application h a is checked; the frame substitutes it for the fixed-a hypothesis. Both inverse and full C1 right homotopy follow without FunExt, extra postulates or a Shared overlay. No source-level converse triangle yet. |

- **QIC** checks `f(s ∧ t)` for an arbitrary neutral source hom over the entire square and both constant faces. The other faces restrict geometrically to the variable interval and do not even entail the disjunction of the endpoints: a boundary-only attempt at the converse fails on a generic edge. This does not establish non-derivability or the other triangle.

- **QID** checks the §3 `has-section` shape as a *single C1 Σ term*: the actual curried inverse together with its right homotopy. The dependent component is checked against the chosen inverse, with explicit substitution across the evaluation and both binders. It does not assert `has-retraction` or whole `is-equiv`.

- **QIE** is a frozen-pin consumer of exactly `CheckedTermEq Γ E YonedaEvaluation.term YonedaEvaluation.type`. It transfers the right homotopy to the literal different map E; its concrete non-identical β-expanded smoke is kernel checked. Merged Core [#280 / `correct.agrees`](https://github.com/higher-category-formalization/rzk-lean-core/blob/27eab37fe45a1f9605fe03c9b2582bdc67c0f36d/RzkSource/C1/YonedaProgram.lean#L114-L130) provides that open comparison for the named source identity in the newer core; reading its signature is not a same-revision integrated build. Its byte reconstruction is zero-level only.

- **QIF–QIG** construct the actual four-face uncurried representable square (sHoTT §8, identity input) for every path presented by an ordinary neutral `g : Marked → A`. QIG retains literal unreduced `(id a)(s)`, `f(s)`, `a`, `f(t)` and uses extension β on genuinely variable sides. Unlike QIC’s arbitrary extension variable, this source arc has a marked-line presentation; no converse or general curried lift is asserted.

- **QIH** proves an iff for the literal four-sided square with arbitrary neutral `f` and body `f(s ∧ t)`: C1 typing is equivalent to just its two variable-face judgments `f(s ∧ t) ≡ f(t)` on `s=1`, and `≡ f(s)` on `t=1`. Necessity inverts extension typing through conversions; sufficiency constructs all ordered overlaps. This is a specific downstream test for Hub #1738’s entailed-equal shape-list functionality, not a new rule, an impossibility claim, an implementation of #1738, or the whole converse.

- **QII** puts both QIH obligations into the C2a interface: exactly two typed substitutions from the same one-coordinate checked observation. It constructs both open maps, their entailed shape equalities and typed equalities on every ordinary variable. `fromFunctionality` consumes the existing #1738 workstream’s functionality for this single observation; it does not prove that premise.

- **QIJ–QIL | Converse, restricted to an actual displayed lift.** QIJ computes three typed β-steps of `yon u x f` for arbitrary `u,x,f`. QIK consumes an actual `d : dhom_f(u,v)` rather than assuming an identity, and projects the contraction of `(v,d)` through J, including after arbitrary typed substitutions. QIL takes literal frozen `evid φ` and `φ x f` as endpoints, checks the variable replacement and the exact three applications of `yon`, and obtains `Id_{C x}(yon(evid φ) x f, φ x f)` **conditional on that displayed lift**. Neither its construction for a neutral `φ,f` nor a function-level converse is claimed.

- **QIM–QIN | Native represented-coefficient Yoneda (backend-independent).** QIM imports the mounted Shared `CompleteSegalSpaces.YonedaEvaluation` alone, constructs a strict simplicial isomorphism of the actual fiber of `X_{b/}→X` over `a` with the ordered mapping space `Map_X(b,a)`, and proves both inverse laws on the specific projections. QIN applies the all-mono theorem to this represented coefficient for a Segal space: `Map_/X(X_{a/},X_{b/})→Map_X(b,a)` has all mono lifts, becomes invertible in Ho(Spaces), and takes the identity section to the original degeneracy. On Δ[1] there is an actual point of Map(R₁,R₀), whereas a putative point of Map(R₀,R₁) would give a nonmonotone 1→0. This is a mapping-space theorem for each pair, not a constructed enriched Yoneda functor or an integration/closure claim.

The modules were checked natively with warnings fatal against warmed, pinned imports; their axiom audits use only the standard Lean axioms. Independent review, whole-package default builds, general dependent Π semantics, checked mRsk proof transport, the comparison with other model conventions and integration remain separate gates.

To reproduce on an initialized checkout with the pinned imports built, run the following from the repository root. Output belongs to a temporary directory, not the tracked tree.

```sh
cd Bridge
lake env sh -eu -c '
  w=$(mktemp -d)
  export LEAN_PATH="$w:$LEAN_PATH"
  for name in QFE QFF QFG QFH QFI QFJ QFK QFL QFM QFN QFO QFP QFQ QFR QFSglue QFS QFT QFU QFV QFW QFX QFY QFZ QGA QGB QGC QGD QGE QGF QGG QGH QGI QGJ QGK QGL QGM QGN QGO QGP QGQ QGR QGS QGT QGU QGV QGW QGX QGZ QHA QHB QHC QHD QHE QHF QHG QHH QHI QHJ QHK QHL QHM QHN QHO QHP QHQ QHU QHV QHW QHX QHY QHZ QIA QIB QIC QID QIE QIF QIG QIH QII QIJ QIK QIL QIM QIN; do
    lean -DwarningAsError=true -o "$w/$name.olean" "tests/FrozenYoneda/$name.lean"
  done

  # Optional #2309 compatibility. HCF_REVIEWED_SHARED names an existing
  # local Shared clone that contains the reviewed #812 commit.
  if test -n "${HCF_REVIEWED_SHARED:-}"; then
    mod=LeanFormalizations/CompleteSegalSpaces/InitialVertexPullback
    sha=68e55fb7d41225729280b2aceff253a74128e8cf
    pin=11ca3f895065d27e58068f596e2cd9b8cebac580
    test "$(git -C "$HCF_REVIEWED_SHARED" rev-parse "$sha:$mod.lean")" = "$pin"
    # Overlay the one file at its actual module path; leave packages read-only.
    dirs=$IFS; IFS=:
    source_lib=
    for d in $LEAN_PATH; do
      if test -e "$d/LeanFormalizations/CompleteSegalSpaces/YonedaEvaluation.olean"; then
        source_lib=$(cd "$d" && pwd); break
      fi
    done
    IFS=$dirs; test -n "$source_lib"
    mkdir -p "$w/LeanFormalizations/CompleteSegalSpaces"
    for f in "$source_lib"/LeanFormalizations/* "$source_lib"/LeanFormalizations/CompleteSegalSpaces/*; do
      target=$w/${f#"$source_lib"/}
      case "$f" in */InitialVertexPullback.*) continue ;; esac
      test -e "$target" || ln -s "$f" "$target"
    done
    git -C "$HCF_REVIEWED_SHARED" show "$sha:$mod.lean" > "$w/$mod.lean"
    test "$(git hash-object "$w/$mod.lean")" = "$pin"
    here=$(pwd)
    lean -R "$w" -DwarningAsError=true -o "$w/$mod.olean" "$w/$mod.lean"
    for name in QGY QHR QHS QHT; do
      lean -DwarningAsError=true -o "$w/$name.olean" "$here/tests/FrozenYoneda/$name.lean"
    done
  fi
'
```
