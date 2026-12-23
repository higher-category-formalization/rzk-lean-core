import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import NativeYonedaPropagation
import NativeYonedaNoComposite
import NativeYonedaFatLeft
/-! Both failures detected on actual maps: the fixed-source projection over the
inner 2-horn is not Reedy-left, and using it as an unrestricted coefficient
gives a non-surjective represented Yoneda evaluation. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.NoComposite
open Pointed
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev π₀ := fatProjection X (v 0)
theorem not_left : ¬ IsReedyLeftFibration π₀ := by
  intro h
  obtain ⟨y,hy⟩ := propagate π₀ h first.val (line e12) (first.property.trans rsrc.symm)
  exact missing ⟨y,hy.trans rdst⟩
theorem not_complete_segal : ¬ IsCompleteSegalSpaceSpec X := by
  intro h
  apply not_left
  exact FatFibration.left h (v 0)
def targetPoint : pt ⟶ V (v 1) π₀ :=
  pullback.lift first.val (𝟙 _) (by rw [Category.id_comp]; exact first.property)
theorem noFamily (f : pt ⟶ D (v 1) π₀) : False := by
  let z := Arguments.applyAt X (v 1) π₀ f (b:=b 2) ⟨line e12,rsrc,rdst⟩
  exact missing ⟨z.val,z.property⟩
theorem fails : ¬ (monomorphisms SSet.{0}).rlp (universal (v 1) π₀) := by
  intro h
  obtain ⟨s,_,_,_,_,_⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms h
  exact noFamily (targetPoint ≫ s)
theorem fails_on_components : ¬ Function.Surjective (SSet.mapπ₀ (universal (v 1) π₀)) := by
  intro h
  obtain ⟨c,_⟩ := h (SSet.π₀.mk (SSet.yonedaEquiv targetPoint))
  obtain ⟨x,_⟩ := SSet.π₀.mk_surjective c
  exact noFamily (SSet.yonedaEquiv.symm x)
end
end NativeYoneda.Staged.NoComposite
#print axioms NativeYoneda.Staged.NoComposite.not_left
#print axioms NativeYoneda.Staged.NoComposite.fails
#print axioms NativeYoneda.Staged.NoComposite.fails_on_components
