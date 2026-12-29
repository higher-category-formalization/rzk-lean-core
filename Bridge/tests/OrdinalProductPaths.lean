import RzkBridge

open CategoryTheory MonoidalCategory Semantics
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge RzkBridge.OrdinalProductPaths
open RzkBridge.SmallReedyDisplay (Over precompose)

namespace RzkBridge.OrdinalProductPaths.Tests

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Pt := pointContext.{0}
private abbrev parameter := fst Pt verticalInterval

private theorem parameter_injective {E : LeanFormalizations.CompleteSegalSpaces.BisimplicialSet.{0}}
    (p : E ⟶ Pt) :
    Function.Injective (fun z : Over p (𝟙 Pt) => precompose z parameter) := by
  intro a b h
  apply Subtype.ext
  have read := congrArg (fun c => verticalEndpoint Pt 0 ≫ c.val) h
  change verticalEndpoint Pt 0 ≫ parameter ≫ a.val =
    verticalEndpoint Pt 0 ≫ parameter ≫ b.val at read
  simpa only [verticalEndpoint_fst_assoc, Category.id_comp] using read

/-- Start the same nonconstant loop in either coordinate. After changing the
test from a point to a cylinder, the two resulting product paths still give
different first coordinates and different second coordinates. -/
theorem independent_coordinates {μ : Cardinal.{0}} (hμ : μ.IsInaccessible) :
    ∃ (A : RealizedTable μ μ Pt)
      (s : Section (ordinalSplit μ) (product A A hμ.isRegular))
      (u v : PathAt hμ (product A A hμ.isRegular) s s (parameter ≫ 𝟙 Pt)),
      let e := pathEquiv A A hμ.isRegular s s hμ (parameter ≫ 𝟙 Pt)
      (e u).1 ≠ (e v).1 ∧ (e u).2 ≠ (e v).2 := by
  obtain ⟨A, a, f, hne, hf, h₀, h₁⟩ := VerticalControl.nonconstant_loop hμ
  let p := left A A hμ.isRegular
  let q := right A A hμ.isRegular
  let s := pair A A hμ.isRegular a a
  let l := (ordinalComprehension μ).mapSection p s
  let r := (ordinalComprehension μ).mapSection q s
  have hl : l.val = a.val := congrArg Subtype.val (pair_projections A A hμ.isRegular a a).1
  have hr : r.val = a.val := congrArg Subtype.val (pair_projections A A hμ.isRegular a a).2
  have makeLoop (b : Section (ordinalSplit μ) A) (hb : b.val = a.val) :
      ∃ c : PathAt hμ A b b (𝟙 Pt), c ≠ VerticalPath.refl A b hμ := by
    let d : VerticalPath.Body A b b (𝟙 Pt) :=
      ⟨f, by simpa only [Category.comp_id] using hf,
        by simpa only [Category.id_comp, hb] using h₀,
        by simpa only [Category.id_comp, hb] using h₁⟩
    let e := VerticalPath.sections A b b hμ
    refine ⟨e.symm d, ?_⟩
    intro h
    have h' := congrArg (fun c => (e c).val) h
    rw [e.apply_symm_apply] at h'
    change f = (VerticalPath.sections A b b hμ (VerticalPath.refl A b hμ)).val at h'
    rw [VerticalPath.sections_refl, hb] at h'
    exact hne h'
  obtain ⟨uₗ, hu⟩ := makeLoop l hl
  obtain ⟨vᵣ, hv⟩ := makeLoop r hr
  let e := pathEquiv A A hμ.isRegular s s hμ (𝟙 Pt)
  let u := e.symm (uₗ, VerticalPath.refl A r hμ)
  let v := e.symm (VerticalPath.refl A l hμ, vᵣ)
  refine ⟨A, s, precompose u parameter, precompose v parameter, ?_⟩
  dsimp only
  rw [pathEquiv_precompose, pathEquiv_precompose]
  change (precompose (e u).1 parameter ≠ precompose (e v).1 parameter) ∧
    (precompose (e u).2 parameter ≠ precompose (e v).2 parameter)
  change (precompose (e (e.symm _)).1 parameter ≠ precompose (e (e.symm _)).1 parameter) ∧
    (precompose (e (e.symm _)).2 parameter ≠ precompose (e (e.symm _)).2 parameter)
  rw [e.apply_symm_apply, e.apply_symm_apply]
  exact ⟨fun h => hu (parameter_injective _ h), fun h => hv (parameter_injective _ h).symm⟩

#print axioms product
#print axioms left
#print axioms right
#print axioms productPullback
#print axioms pair
#print axioms pair_projections
#print axioms bodyEquiv
#print axioms PathAt
#print axioms pathEquiv
#print axioms pathEquiv_cylinders
#print axioms pathEquiv_precompose
#print axioms pathEquiv_refl
#print axioms independent_coordinates

end

end RzkBridge.OrdinalProductPaths.Tests
