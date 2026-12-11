import RzkBridge.BisimplicialPullback

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge

private def constSpace : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ (Functor.const Degree : SSet.{0} ⥤ BisimplicialSet.{0})

private instance : PreservesLimits constSpace := by
  unfold constSpace
  infer_instance

private def sourceProj : PUnit ⟶ Bool := ↾fun _ => true
private def targetProj : PUnit ⟶ Bool := ↾fun _ => false
private def swap : Bool ⟶ Bool := ↾Bool.not
private def fromPullback : PUnit ⟶ PUnit := 𝟙 _

private theorem square : IsPullback fromPullback targetProj sourceProj swap := by
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · intro x y _
    exact Subsingleton.elim x y
  · intro e b hb
    cases b with
    | false => exact ⟨e, rfl, rfl⟩
    | true =>
        change true = false at hb
        contradiction

private theorem squareSpace :
    IsPullback (constSpace.map fromPullback) (constSpace.map targetProj)
      (constSpace.map sourceProj) (constSpace.map swap) :=
  square.map constSpace

private def degreeZero : Degree := Opposite.op (SimplexCategory.mk 0)

private abbrev fibers (b : Bool) :=
  Fiber (constSpace.map targetProj) (m := degreeZero) (n := degreeZero) b

-- The actual cartesian square swaps the occupied and unoccupied base vertices.
example : Nonempty (fibers false) := ⟨⟨PUnit.unit, rfl⟩⟩
example : IsEmpty (fibers true) := ⟨fun x => Bool.noConfusion x.2⟩

noncomputable example :
    Fiber (constSpace.map targetProj) (m := degreeZero) (n := degreeZero) false ≃
      Fiber (constSpace.map sourceProj) (m := degreeZero) (n := degreeZero) true :=
  fiberEquiv squareSpace false

example (b : Bool) : Cardinal.mk (fibers b) < Cardinal.aleph0 := by
  have : Finite (((constSpace.obj PUnit).obj degreeZero).obj degreeZero) := by
    change Finite PUnit
    infer_instance
  have finiteFiber : Finite (fibers b) := Finite.of_injective Subtype.val Subtype.val_injective
  exact @Cardinal.lt_aleph0_of_finite _ finiteFiber

#print axioms RzkBridge.fiberEquiv
#print axioms RzkBridge.fiberEquiv_natural
#print axioms RzkBridge.fiberEquiv_symm_natural
#print axioms RzkBridge.SmallReedyDisplay.baseChange
