import NativeYonedaOrdinaryNerve
import NativeYonedaStrictSegal
import NativeYonedaAnyBase
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.Ordinary
open Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev base (C : Type u) [SmallCategory C] := verticallyDiscrete.obj (nerve C)
theorem left (C : Type u) [SmallCategory C] (b : Vertex (base C)) :
    IsReedyLeftFibration (fatProjection (base C) b) := by
  let X := base C
  let : IsIso (compare X b) := ordinary_nerve_iso C b
  have h : IsPullback (inv (compare X b)) (fatProjection X b) (covariantRepresentableProjection X b) (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [← compare_over,IsIso.inv_hom_id_assoc,Category.comp_id]⟩
  have ho := isReedyLeftFibration_covariantRepresentableProjection (OrdinaryBase.segal (nerve C)) b
  exact ⟨isReedyFibration_of_isPullback h ho.1,fun n => (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_relativeHorizontalRestriction_of_isPullback h (horizontalInitialVertex n)) (ho.2 n)⟩
/-- Both inputs are the *actual* fat source-argument families, evaluated at
the marked identity of a. Applies in particular to one-object groups. -/
theorem actual (C : Type u) [SmallCategory C] (a b : Vertex (base C)) :
    (monomorphisms SSet.{u}).rlp (universal a (fatProjection (base C) b)) :=
  Prefix.evaluation_any a _ (left C b)
end
end NativeYoneda.Staged.Ordinary
#print axioms NativeYoneda.Staged.Ordinary.actual
