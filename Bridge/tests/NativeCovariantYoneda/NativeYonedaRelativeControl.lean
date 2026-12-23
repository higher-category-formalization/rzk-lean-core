import NativeYonedaRelativeStrictEvaluation
open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen
namespace NativeYoneda.Staged.RelativeFamilies
open Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- Relative restrictions of an isomorphism are isomorphisms, including
over a vertically varying, nonfibrant base. -/
theorem restriction_iso {X E : BisimplicialSet.{u}} (p : E ⟶ X) [IsIso p]
    {K L : SSet.{u}} (i : K ⟶ L) : IsIso (relativeHorizontalRestriction p i) := by
  let : IsIso (horizontalWeightedLimitMap p K) := Functor.map_isIso (horizontalWeightedLimitFunctor K) p
  let : IsIso (horizontalWeightedLimitMap p L) := Functor.map_isIso (horizontalWeightedLimitFunctor L) p
  let q := pullback.snd (horizontalWeightedLimitMap p K) (horizontalRestriction X i)
  let : IsIso q := by dsimp only [q]; infer_instance
  let : IsIso (relativeHorizontalRestriction p i ≫ q) := by
    dsimp only [q]; rw [relativeHorizontalRestriction_snd]; infer_instance
  exact IsIso.of_isIso_comp_right _ q
theorem iso_left {X E : BisimplicialSet.{u}} (p : E ⟶ X) [IsIso p] : IsReedyLeftFibration p := by
  constructor
  · apply (isReedyFibration_iff_relativeHorizontalRestriction_boundary p).2
    intro n; let : IsIso _ := restriction_iso p (SSet.boundary n).ι
    infer_instance
  · intro n A B j _
    let : IsIso _ := restriction_iso p (horizontalInitialVertex n)
    infer_instance
/-- The walking isomorphism has distinct literal vertices despite an actual
invertible edge connecting them; its rows cannot satisfy absolute discreteness. -/
theorem walking_not_constant : ¬ Flat.LocallyConstant SSet.coherentIso.{0} := by
  intro h
  have f := ConcreteCategory.congr_hom (Flat.equal_faces h) SSet.coherentIso.hom.edge
  have e : SSet.coherentIso.x₁ = SSet.coherentIso.x₀ :=
    SSet.coherentIso.hom.tgt_eq.symm.trans (f.trans SSet.coherentIso.hom.src_eq)
  have bad : WalkingIso.one = WalkingIso.zero := congrArg nerveEquiv e
  cases bad
/-- Applies to an actual Reedy-left coefficient with nonconstant vertical
total space: absolute discreteness fails, relative determinacy holds and the
actual identity-evaluation is an isomorphism. -/
theorem separation :
    let X := verticalParameter SSet.coherentIso.{0}
    let p := 𝟙 X
    IsReedyLeftFibration p ∧ VerticalDetermined p ∧
    ¬ FlatFamilies.VerticalLocallyConstant X ∧ ∀ a : Vertex X, IsIso (universal a p) := by
  intro X p
  have h : VerticalDetermined p := fun n => RelativeFlat.id_determined (X.obj n)
  exact ⟨iso_left p,h,(fun c => walking_not_constant (c (op ⦋0⦌))),fun a => iso a p (iso_left p) h⟩
end
end NativeYoneda.Staged.RelativeFamilies
#print axioms NativeYoneda.Staged.RelativeFamilies.separation
