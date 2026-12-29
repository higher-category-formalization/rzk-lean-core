import RzkBridge

open CategoryTheory MonoidalCategory Semantics
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces RzkBridge RzkBridge.OrdinalPathBaseChange

namespace RzkBridge.OrdinalPathBaseChange.Tests

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Pt := pointContext.{0}
private abbrev parameter := fst Pt verticalInterval

private theorem distinct_endpoints : verticalEndpoint Pt 0 ≠ verticalEndpoint Pt 1 := by
  intro h
  have eq := congrArg (fun f : Pt ⟶ Pt ⊗ verticalInterval =>
    SSet.stdSimplex.obj₀Equiv ((f.app zeroDegree).app zeroDegree PUnit.unit).2) h
  exact (by decide : (0 : Fin 2) ≠ 1) eq

private theorem parameter_not_iso : ¬ IsIso parameter := by
  intro h
  let : IsIso parameter := h
  apply distinct_endpoints
  exact (cancel_mono parameter).mp ((verticalEndpoint_fst Pt 0).trans (verticalEndpoint_fst Pt 1).symm)

/-- The base change from the vertical interval to a point reads back the
original loop at the cylinder parameter, where it remains distinct from the
constant cylinder with the same two ends. -/
theorem nonconstant_across_base_change {μ : Cardinal.{0}} (hμ : μ.IsInaccessible) :
    ¬ IsIso parameter ∧
      ∃ (A : RealizedTable μ μ Pt) (a : Section (ordinalSplit μ) A)
        (s : Section (ordinalSplit μ) (VerticalPath.form A a a hμ)),
        let P := ordinalComprehension μ
        let a' := P.reindex parameter a
        let s' := (P.reindex parameter s).transport (VerticalPath.form_reindex A a a parameter hμ)
        (VerticalPath.sections (A.reindex parameter) a' a' hμ s').val ≫
          A.property.regular.reindexMap parameter ≠
            (parameter ▷ verticalInterval) ≫ fst Pt verticalInterval ≫ a.val := by
  refine ⟨parameter_not_iso, ?_⟩
  obtain ⟨A, a, loop, nonconstant, over, leftEnd, rightEnd⟩ := VerticalControl.nonconstant_loop hμ
  let body : VerticalPath.Body A a a (𝟙 Pt) :=
    ⟨loop, by simpa only [Category.comp_id] using over,
      by simpa only [Category.id_comp] using leftEnd,
      by simpa only [Category.id_comp] using rightEnd⟩
  let s := (VerticalPath.sections A a a hμ).symm body
  have hs : (VerticalPath.sections A a a hμ s).val = loop :=
    congrArg Subtype.val ((VerticalPath.sections A a a hμ).apply_symm_apply body)
  refine ⟨A, a, s, ?_⟩
  dsimp only
  rw [sections_reindex, hs]
  intro eq
  have read := congrArg (fun f => (verticalEndpoint Pt 0 ▷ verticalInterval) ≫ f) eq
  apply nonconstant
  simpa only [← comp_whiskerRight_assoc, verticalEndpoint_fst, id_whiskerRight, Category.id_comp]
    using read

#print axioms reindexMap
#print axioms cartesian
#print axioms atTests
#print axioms atTests_val
#print axioms atTests_symm_val
#print axioms atTests_cylinder
#print axioms pathsOver_pair
#print axioms sections_reindex
#print axioms nonconstant_across_base_change

end

end RzkBridge.OrdinalPathBaseChange.Tests
