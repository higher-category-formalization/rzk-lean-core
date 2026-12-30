import RzkBridge
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.HorizontalColumnCounit
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RzkBridge.RelativeTriangleTransport.Tests

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev triangle := (Δ[2] : SSet.{0})
private abbrev V := CategoryTheory.nerve (ULift.{0} (Fin 3))
private abbrev U := SSet.coherentIso.{0} ⨯ V
private abbrev X := coherentNerve.obj U
private abbrev π : U ⟶ V := prod.snd
private abbrev f := coherentNerve.map π
private abbrev atZero := SSet.stdSimplex.δ.{0} (1 : Fin 2)
private abbrev atOne := SSet.stdSimplex.δ.{0} (0 : Fin 2)
private abbrev long := horizontalRestriction X (SSet.stdSimplex.δ.{0} (1 : Fin 3))

private theorem reedy : IsReedyFibration f := by
  apply coherentNerve_isReedyFibration_of_quasicategoryIsofibrations
  exact SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
    (SSet.quasicategoryIsofibrations_terminal_from SSet.coherentIso)

private def raw : triangle ⊗ ordinalGroupoidNerve.obj ⦋1⦌ ⟶ U :=
  prod.lift (snd _ _ ≫ ordinalGroupoidOneIso.hom) (fst _ _ ≫ (SSet.stdSimplex.isoNerve 2).hom)

private def moving : I ⟶ horizontalWeightedLimit X triangle :=
  SSet.yonedaEquiv.symm ((coherentNerveSimplexEquiv U ⦋2⦌ ⦋1⦌).symm raw) ≫
    (horizontalWeightedLimitStdSimplex X 2).inv

private theorem readMoving : moving ≫ (horizontalWeightedLimitStdSimplex X 2).hom =
    SSet.yonedaEquiv.symm ((coherentNerveSimplexEquiv U ⦋2⦌ ⦋1⦌).symm raw) := by
  simp [moving]

/-- The target is the entire nondegenerate triangle at every time. -/
theorem target_fixed :
    coherentNerveSimplexEquiv V ⦋2⦌ ⦋1⦌ (SSet.yonedaEquiv
      (moving ≫ horizontalWeightedLimitMap f triangle ≫
        (horizontalWeightedLimitStdSimplex (coherentNerve.obj V) 2).hom)) =
      fst triangle (ordinalGroupoidNerve.obj ⦋1⦌) ≫ (SSet.stdSimplex.isoNerve 2).hom := by
  rw [horizontalWeightedLimitStdSimplex_natural f 2, ← Category.assoc moving, readMoving,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, coherentNerveSimplexEquiv_map,
    Equiv.apply_symm_apply]
  exact prod.lift_snd _ _

private theorem longEndpoint (e : Fin 2) :
    coherentNerveSimplexEquiv U ⦋1⦌ ⦋0⦌ (SSet.yonedaEquiv
      (SSet.stdSimplex.δ e ≫ moving ≫ long ≫ (horizontalWeightedLimitStdSimplex X 1).hom)) =
      (SSet.stdSimplex.δ (1 : Fin 3) ▷ ordinalGroupoidNerve.obj ⦋0⦌) ≫
        (triangle ◁ ordinalGroupoidNerve.map (SimplexCategory.δ e)) ≫ raw := by
  let d := SimplexCategory.δ (1 : Fin 3)
  have square : long ≫ (horizontalWeightedLimitStdSimplex X 1).hom =
      (horizontalWeightedLimitStdSimplex X 2).hom ≫ X.map d.op :=
    (horizontalRestrictionStdSimplexArrowIso X d).hom.w.symm
  rw [square, ← Category.assoc moving]
  rw [readMoving, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply]
  rw [coherentNerveSimplexEquiv_horizontal]
  change (SSet.stdSimplex.δ (1 : Fin 3) ▷ ordinalGroupoidNerve.obj ⦋0⦌) ≫
    coherentNerveSimplexEquiv U ⦋2⦌ ⦋0⦌
      (((X.obj (op ⦋2⦌)).map (SimplexCategory.δ e).op)
        ((coherentNerveSimplexEquiv U ⦋2⦌ ⦋1⦌).symm raw)) = _
  rw [coherentNerveSimplexEquiv_vertical, Equiv.apply_symm_apply]

private theorem moving_long : atZero ≫ moving ≫ long ≠ atOne ≫ moving ≫ long := by
  intro same
  have readings := congrArg (fun h : (Δ[0] : SSet.{0}) ⟶ horizontalWeightedLimit X I =>
    coherentNerveSimplexEquiv U ⦋1⦌ ⦋0⦌
      (SSet.yonedaEquiv (h ≫ (horizontalWeightedLimitStdSimplex X 1).hom))) same
  simp only [Category.assoc] at readings
  rw [longEndpoint, longEndpoint] at readings
  have readColor (e : Fin 2) :
      ((SSet.stdSimplex.δ (1 : Fin 3) ▷ ordinalGroupoidNerve.obj ⦋0⦌) ≫
        (triangle ◁ ordinalGroupoidNerve.map (SimplexCategory.δ e)) ≫ raw) ≫
        (prod.fst : U ⟶ SSet.coherentIso.{0}) =
        snd I _ ≫ ordinalGroupoidNerve.map (SimplexCategory.δ e) ≫ ordinalGroupoidOneIso.hom := by
    have rawColor : raw ≫ (prod.fst : U ⟶ SSet.coherentIso.{0}) =
        snd _ _ ≫ ordinalGroupoidOneIso.hom := prod.lift_fst _ _
    simp only [Category.assoc, rawColor, whiskerLeft_snd_assoc, whiskerRight_snd_assoc]
  have colors := congrArg (· ≫ (prod.fst : U ⟶ SSet.coherentIso.{0})) readings
  rw [readColor, readColor] at colors
  let probe := lift atZero (simplexToOrdinalGroupoid.{0}.app ⦋0⦌)
  have readingsAtVertex := congrArg (probe ≫ ·) colors
  have readVertex (e : Fin 2) :
      probe ≫ snd I _ ≫ ordinalGroupoidNerve.map (SimplexCategory.δ e) ≫
        ordinalGroupoidOneIso.hom =
      SSet.stdSimplex.δ e ≫ SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge := by
    simp only [probe, lift_snd_assoc]
    rw [← Category.assoc, ← simplexToOrdinalGroupoid.naturality (SimplexCategory.δ e),
      Category.assoc, ordinalGroupoidOneIso_forwardEdge]
    rfl
  rw [readVertex, readVertex] at readingsAtVertex
  have vertices := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) readingsAtVertex
  simp only [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at vertices
  have colorsDiffer := SSet.coherentIso.hom.src_eq.symm.trans
    (vertices.trans SSet.coherentIso.hom.tgt_eq)
  have : false = true :=
    congrArg (fun x : SSet.coherentIso.{0} _⦋0⦌ => WalkingIso.equivBool x.left) colorsDiffer
  exact Bool.noConfusion this

private def timeAtOne : I ⟶ I ⊗ I :=
  lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))

private def movingOver : I ⊗ I ⟶ horizontalWeightedLimit X triangle :=
  fst _ _ ≫ moving

private def given := movingOver ≫ restriction f

/-- The original path of boundaries admits a lift keeping the vertex-zero
subfamily, its initial triangle and the specified whole target. -/
theorem moving_lift :
    ∃ k : I ⊗ I ⟶ horizontalWeightedLimit X triangle,
      (atZero ▷ I) ≫ k = (atZero ▷ I) ≫ movingOver ∧
      (I ◁ atZero) ≫ k = (I ◁ atZero) ≫ movingOver ∧
      k ≫ restriction f = given ∧
      (∀ j : Fin 3, k ≫ horizontalRestriction X (SSet.stdSimplex.δ j) =
        given ≫ pullback.fst _ _ ≫ boundaryFace X j) ∧
      k ≫ horizontalWeightedLimitMap f triangle = given ≫ pullback.snd _ _ := by
  obtain ⟨k, hend, hold, hk⟩ := exists_lift f reedy 1 atZero
    ((atZero ▷ I) ≫ movingOver) ((I ◁ atZero) ≫ movingOver) given
    (by rw [← Category.assoc, ← Category.assoc, whisker_exchange])
    (by rw [given, Category.assoc]) (by rw [given, Category.assoc])
  exact ⟨k, hend, hold, hk, (lift_faces f k given hk).1, (lift_faces f k given hk).2⟩

/-- Even over one parameter vertex, the actual long face cannot be made
constant in vertical time by changing the choice of lift. -/
theorem no_stationary_diagonal (k : I ⊗ I ⟶ horizontalWeightedLimit X triangle)
    (hk : k ≫ restriction f = given) :
    atZero ≫ timeAtOne ≫ k ≫ long ≠ atOne ≫ timeAtOne ≫ k ≫ long := by
  have face : k ≫ long = movingOver ≫ long := by
    exact ((lift_faces f k given hk).1 1).trans ((lift_faces f movingOver given rfl).1 1).symm
  have alive : timeAtOne ≫ movingOver = moving := by
    simp [timeAtOne, movingOver]
  simpa only [face, ← Category.assoc timeAtOne, alive] using moving_long

end
end RzkBridge.RelativeTriangleTransport.Tests

#print axioms RzkBridge.RelativeTriangleTransport.endpointRestriction_rlp
#print axioms RzkBridge.RelativeTriangleTransport.exists_lift
#print axioms RzkBridge.RelativeTriangleTransport.restriction_face
#print axioms RzkBridge.RelativeTriangleTransport.lift_faces
#print axioms RzkBridge.RelativeTriangleTransport.Tests.target_fixed
#print axioms RzkBridge.RelativeTriangleTransport.Tests.moving_lift
#print axioms RzkBridge.RelativeTriangleTransport.Tests.no_stationary_diagonal
