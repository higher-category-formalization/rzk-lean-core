import QGA
import QGB
open CategoryTheory CategoryTheory.MonoidalClosed CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QGC
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev E := coherentNerve.obj QFZ.BG
abbrev T := QFT.X 0
abbrev a := QFT.root 0
def p : E ⟶ T := vertexObjectIsTerminal.from E
theorem left : IsReedyLeftFibration p := by
  have := QFZ.BGkan
  exact QGA.coherent_left QFZ.BG vertexObjectIsTerminal p
abbrev F := QFN.Fiber p a
def pointWeight (A : SSet.{0}) : (ihom (Δ[0] : SSet.{0})).obj A ≅ A := by
  let e : (Δ[0] : SSet.{0}) ≅ (𝟙_ SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  exact ((internalHom.mapIso e.symm.op).app A) ≪≫ MonoidalClosed.unitIsoSelf A
def rowIso : E.obj (op ⦋0⦌) ≅ QFZ.BG := by
  have := QGB.comparison_iso QFZ.C
  exact (horizontalWeightedLimitStdSimplex E 0).symm ≪≫
    coherentNerveWeightedLimitIso (Δ[0] : SSet.{0}) QFZ.BG ≪≫
    ordinalGroupoidSingular.mapIso (pointWeight QFZ.BG) ≪≫ asIso (QGB.restriction QFZ.C)
def fiberIso : F ≅ QFZ.BG := by
  let j : (Δ[0] : SSet.{0}) ⟶ T.obj (op ⦋0⦌) := SSet.const a
  have t := vertexObjectIsTerminal.isTerminalObj ((evaluation SimplexCategoryᵒᵖ SSet.{0}).obj (op ⦋0⦌)) _
  let : IsIso j := isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ t j
  let v := pullback.fst (p.app (op ⦋0⦌)) j
  let : IsIso v := inferInstanceAs (IsIso (pullback.fst _ j))
  exact asIso v ≪≫ rowIso
/-- The genuine left coefficient and the earlier standalone product control
give isomorphic strict fibers here; the nonidentity loop transfers in the
homotopy category rather than as an inequality between raw 1-simplices. -/
theorem nontrivial_loop : ∃ t : SSet.hoFunctor.obj F, ∃ f : t ⟶ t, IsIso f ∧ f ≠ 𝟙 t := by
  let e := SSet.hoFunctor.mapIso ((asIso QFZ.label) ≪≫ fiberIso.symm)
  let Y := (Cat.equivOfIso e).functor
  obtain ⟨t,f,hi,ne⟩ := QFZ.nontrivial_loop
  refine ⟨Y.obj t,Y.map f,Functor.map_isIso _ _,?_⟩
  intro h
  exact ne (Y.map_injective (h.trans (Y.map_id t).symm))
theorem kan : F.KanComplex := kanComplex_covariantYonedaFiber left.1 a
theorem normalized (l m : ℕ) : ∃ s : QFL.Fam p a F, QFG.realize p a _ s (QFG.bodySpine l m) = 𝟙 _ :=
  QFX.normalized_section p left l m
#print axioms left
#print axioms fiberIso
#print axioms nontrivial_loop
#print axioms kan
#print axioms normalized
end
end QGC
