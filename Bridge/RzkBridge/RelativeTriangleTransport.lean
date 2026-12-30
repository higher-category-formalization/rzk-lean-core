import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Vertical transport of an ordered triangle

The relative matching object retains the three ordered source faces and the whole
target triangle. The comparison below lifts a given path in this object while
preserving an existing triangle at the selected endpoint and an existing path on
a vertical subobject.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial SSet.modelCategoryQuillen

namespace RzkBridge.RelativeTriangleTransport

universe u

variable {X Y : BisimplicialSet.{u}} {S T : SSet.{u}}

/-- The relative restriction for the whole boundary of the actual ordered triangle. -/
noncomputable abbrev restriction (f : X ⟶ Y) :=
  relativeHorizontalRestriction f (SSet.boundary.{u} 2).ι

/-- Evaluation of a triangular boundary at the face omitting vertex `j`.
The two short faces are `2` and `0`, and the long face is `1`. -/
abbrev boundaryFace (X : BisimplicialSet.{u}) (j : Fin 3) :=
  horizontalRestriction X (SSet.boundary.ι.{u} j)

theorem restriction_face (f : X ⟶ Y) (j : Fin 3) :
    restriction f ≫ pullback.fst _ _ ≫ boundaryFace X j =
      horizontalRestriction X (SSet.stdSimplex.δ j) := by
  rw [relativeHorizontalRestriction_fst_assoc]
  ext d x
  exact SSet.boundary.ι_ι_assoc (n := 1) j (show Δ[2] ⟶ horizontalColumn X d from x)

open SSet in
private theorem anodyne_coface (e : Fin 2) : anodyneExtensions (stdSimplex.δ.{u} e) := by
  have h : horn.{u} 1 e.rev = stdSimplex.face {e}ᶜ := by
    apply le_antisymm _ (face_le_horn _ _ ((by decide : ∀ x : Fin 2, x ≠ x.rev) e))
    rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨k, hk⟩
    obtain rfl := (by decide : ∀ x y : Fin 2, x ≠ y.rev → x = y) k e hk
    exact le_rfl
  rw [← stdSimplex.faceSingletonComplIso_hom_ι]
  apply anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
  rw [← h]
  exact anodyneExtensions.horn_ι _

/-- The endpoint comparison sends a lifted vertical path to its value on
`δ e` and the entire path in the relative matching object. -/
noncomputable abbrev endpointRestriction (f : X ⟶ Y) (e : Fin 2) :=
  (Functor.PullbackObjObj.ofHasPullback (MonoidalClosed.internalHom (C := SSet.{u}))
    (SSet.stdSimplex.δ e) (restriction f)).π

/-- The endpoint comparison for a Reedy fibration has the right lifting
property against all vertical monomorphisms. -/
theorem endpointRestriction_rlp (f : X ⟶ Y) (hf : IsReedyFibration f) (e : Fin 2) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (endpointRestriction f e) := by
  intro A B i hi
  let : Mono i := hi
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (SSet.stdSimplex.δ e) i
  let Q := Functor.PullbackObjObj.ofHasPullback (MonoidalClosed.internalHom (C := SSet.{u}))
    (SSet.stdSimplex.δ e) (restriction f)
  apply (MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff P Q).1
  have hp : Fibration (restriction f) :=
    (isReedyFibration_iff_relativeHorizontalRestriction_boundary f).1 hf 2
  exact SSet.anodyneExtensions_pushoutObjObjι' P (anodyne_coface e) _
    ((HomotopicalAlgebra.fibration_iff _).1 hp)

/-- Lift a specified path in the relative matching object. The lift keeps the
supplied endpoint triangle and agrees with a supplied path on a subobject. -/
theorem exists_lift (f : X ⟶ Y) (hf : IsReedyFibration f) (e : Fin 2)
    (i : S ⟶ T) [Mono i]
    (atEndpoint : (Δ[0] : SSet.{u}) ⊗ T ⟶ horizontalWeightedLimit X Δ[2])
    (onSubobject : (Δ[1] : SSet.{u}) ⊗ S ⟶ horizontalWeightedLimit X Δ[2])
    (prescribed : (Δ[1] : SSet.{u}) ⊗ T ⟶
      relativeHorizontalRestrictionTarget f (SSet.boundary.{u} 2).ι)
    (agree : (SSet.stdSimplex.δ e ▷ S) ≫ onSubobject = ((Δ[0] : SSet.{u}) ◁ i) ≫ atEndpoint)
    (endpointOver : atEndpoint ≫ restriction f = (SSet.stdSimplex.δ e ▷ T) ≫ prescribed)
    (subobjectOver : onSubobject ≫ restriction f = ((Δ[1] : SSet.{u}) ◁ i) ≫ prescribed) :
    ∃ k : (Δ[1] : SSet.{u}) ⊗ T ⟶ horizontalWeightedLimit X Δ[2],
      (SSet.stdSimplex.δ e ▷ T) ≫ k = atEndpoint ∧
      ((Δ[1] : SSet.{u}) ◁ i) ≫ k = onSubobject ∧ k ≫ restriction f = prescribed := by
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (SSet.stdSimplex.δ e) i
  let Q := Functor.PullbackObjObj.ofHasPullback (MonoidalClosed.internalHom (C := SSet.{u}))
    (SSet.stdSimplex.δ e) (restriction f)
  have liftProperty : HasLiftingProperty P.ι (restriction f) :=
    (MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff P Q).2
      (endpointRestriction_rlp f hf e i inferInstance)
  let top := P.isPushout.desc onSubobject atEndpoint agree
  have onLeft : P.inl ≫ top = onSubobject := P.isPushout.inl_desc _ _ _
  have onRight : P.inr ≫ top = atEndpoint := P.isPushout.inr_desc _ _ _
  let sq : CommSq top P.ι (restriction f) prescribed := ⟨P.hom_ext
    (by rw [← Category.assoc, onLeft, P.inl_ι_assoc]; exact subobjectOver)
    (by rw [← Category.assoc, onRight, P.inr_ι_assoc]; exact endpointOver)⟩
  let : sq.HasLift := liftProperty.sq_hasLift sq
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · exact (P.inr_ι_assoc _).symm.trans ((congrArg (P.inr ≫ ·) sq.fac_left).trans onRight)
  · exact (P.inl_ι_assoc _).symm.trans ((congrArg (P.inl ≫ ·) sq.fac_left).trans onLeft)

/-- Reading a lift gives the prescribed ordered source faces and the prescribed
whole target triangle. These equalities hold on the original vertical domain. -/
theorem lift_faces {U : SSet.{u}} (f : X ⟶ Y) (k : U ⟶ horizontalWeightedLimit X Δ[2])
    (prescribed : U ⟶ relativeHorizontalRestrictionTarget f (SSet.boundary.{u} 2).ι)
    (over : k ≫ restriction f = prescribed) :
    (∀ j : Fin 3, k ≫ horizontalRestriction X (SSet.stdSimplex.δ j) =
      prescribed ≫ pullback.fst _ _ ≫ boundaryFace X j) ∧
      k ≫ horizontalWeightedLimitMap f Δ[2] = prescribed ≫ pullback.snd _ _ := by
  constructor
  · intro j
    rw [← restriction_face f j, ← Category.assoc, ← Category.assoc, over, Category.assoc]
  · rw [← relativeHorizontalRestriction_snd f (SSet.boundary.{u} 2).ι, ← Category.assoc, over]

end RzkBridge.RelativeTriangleTransport
