import NativeYonedaBaseChange
import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestrictionBaseChange
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Pointed.BaseChange
open Ambient Families
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Y E T V : BisimplicialSet.{u}} (f : X ⟶ Y) (a : Vertex X)
variable (p : E ⟶ Y)
theorem pointFiber_pb : IsPullback
    (pullback.fst ((pulled f p).app (op ⦋0⦌)) (SSet.const a : pt ⟶ _) ≫ (pullback.snd f p).app _)
    (pullback.snd ((pulled f p).app (op ⦋0⦌)) (SSet.const a : pt ⟶ _))
    (p.app (op ⦋0⦌)) (SSet.const (image f a) : pt ⟶ _) := by
  let R := (CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)
  have h : IsPullback ((pullback.snd f p).app (op ⦋0⦌)) ((pulled f p).app _)
      (p.app _) (f.app _) := ((IsPullback.of_hasPullback f p).flip.map R)
  have k := (IsPullback.of_hasPullback ((pulled f p).app (op ⦋0⦌)) (SSet.const a : pt ⟶ _)).paste_horiz h
  simpa only [SSet.const_comp,image_computation] using k

theorem fiber_iso : IsIso (fiberMap f a p) := by
  have e := pointFiber_pb f a p
  have h : fiberMap f a p = e.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [fiberMap,pullback.lift_fst,e.isoPullback_hom_fst]
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  rw [h]; infer_instance

theorem pull_reparam {W : BisimplicialSet.{u}} (F : Family (image f a) W p) (v : V ⟶ W) :
    pullFamily f a p (reparam F v) = reparam (pullFamily f a p F) v := by
  apply family_ext
  intro T A
  rfl

def familyChange {K : SSet.{u}} (φ : K ⟶ verticalSliceMappingSpace p (fatProjection Y (image f a))) :
    K ⟶ verticalSliceMappingSpace (pulled f p) (fatProjection X a) :=
  (mappingFamilies a (pulled f p) K).symm (pullFamily f a p (mappingFamilies _ p K φ))

theorem change_natural {K L : SSet.{u}} (r : K ⟶ L) (φ : L ⟶ verticalSliceMappingSpace p (fatProjection Y (image f a))) :
    familyChange f a p (r ≫ φ) = r ≫ familyChange f a p φ := by
  apply (mappingFamilies a (pulled f p) K).injective
  rw [familyChange,Equiv.apply_symm_apply,mappingFamilies_natural,pull_reparam,
    mappingFamilies_natural,familyChange,Equiv.apply_symm_apply]

def restriction : verticalSliceMappingSpace p (fatProjection Y (image f a)) ⟶
    verticalSliceMappingSpace (pulled f p) (fatProjection X a) := familyChange f a p (𝟙 _)

theorem actual_square : (restriction f a p ≫ fatEvaluation (pulled f p) a) ≫ fiberMap f a p =
    fatEvaluation p (image f a) := by
  simpa only [restriction,familyChange,Category.id_comp] using evaluation_square f a p _ (𝟙 _)

theorem left_pull (hp : IsReedyLeftFibration p) : IsReedyLeftFibration (pulled f p) := by
  let h := (IsPullback.of_hasPullback f p).flip
  refine ⟨isReedyFibration_of_isPullback h hp.1, fun n => ?_⟩
  exact (MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_relativeHorizontalRestriction_of_isPullback h (horizontalInitialVertex n)) (hp.2 n)

/-- Pointed change of base on *the actual mapping spaces* is an equivalence,
even though no full-faithfulness or equivalence of the base map was assumed.
In particular naturality has not been inferred from two pointwise equivalences. -/
theorem restriction_equivalence (hX : IsCompleteSegalSpaceSpec X) (hY : IsCompleteSegalSpaceSpec Y)
    (hp : IsReedyLeftFibration p) : SSet.categoricalEquivalences (restriction f a p) := by
  let : IsIso (fiberMap f a p) := fiber_iso f a p
  have he := SSet.categoricalEquivalence_of_rlp_monomorphisms (fatEvaluation_rlp hX _ (left_pull f p hp) a)
  have hr := SSet.categoricalEquivalences.comp_mem _ _ he (SSet.categoricalEquivalences.of_isIso (fiberMap f a p))
  apply SSet.categoricalEquivalences.of_postcomp _ _ hr
  rw [← Category.assoc,actual_square]
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms (fatEvaluation_rlp hY _ hp _)
end
end NativeYoneda.Pointed.BaseChange
#print axioms NativeYoneda.Pointed.BaseChange.fiber_iso
#print axioms NativeYoneda.Pointed.BaseChange.actual_square
#print axioms NativeYoneda.Pointed.BaseChange.restriction_equivalence
