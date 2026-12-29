import RzkBridge

open CategoryTheory Limits MonoidalCategory Semantics Cardinal
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open RzkBridge.SmallReedyDisplay (Over)

namespace RzkBridge.BasedTransport.Tests

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Pt := pointContext.{0}

variable {μ : Cardinal.{0}} (hμ : μ.IsInaccessible) (A : RealizedTable μ μ Pt)
variable (a : Section (ordinalSplit μ) A)

private abbrev coefficient := A.reindex A.display.proj
private abbrev fiberMap := A.property.regular.reindexMap A.display.proj

private def initial : Over (coefficient A).display.proj a.val :=
  let sq := A.display_reindex A.display.proj
  ⟨sq.lift a.val a.val rfl, sq.lift_snd _ _ _⟩

private def assemble (second : context hμ a ⊗ verticalInterval ⟶ A.display.total) :
    context hμ a ⊗ verticalInterval ⟶ (coefficient A).display.total :=
  (A.display_reindex A.display.proj).lift second (cylinder hμ a).val
    (pointContextIsTerminal.hom_ext _ _)

private theorem assemble_fiber (second : context hμ a ⊗ verticalInterval ⟶ A.display.total) :
    assemble hμ A a second ≫ fiberMap A = second :=
  (A.display_reindex A.display.proj).lift_fst _ _ _

private theorem assemble_over (second : context hμ a ⊗ verticalInterval ⟶ A.display.total) :
    assemble hμ A a second ≫ (coefficient A).display.proj = (cylinder hμ a).val :=
  (A.display_reindex A.display.proj).lift_snd _ _ _

private theorem assemble_start (second : context hμ a ⊗ verticalInterval ⟶ A.display.total)
    (start : verticalEndpoint _ 0 ≫ second = base hμ a ≫ a.val) :
    verticalEndpoint _ 0 ≫ assemble hμ A a second = base hμ a ≫ (initial A a).val := by
  have initialFiber : (initial A a).val ≫ fiberMap A = a.val :=
    (A.display_reindex A.display.proj).lift_fst _ _ _
  apply (A.display_reindex A.display.proj).hom_ext
  · rw [Category.assoc, Category.assoc, assemble_fiber, initialFiber, start]
  · rw [Category.assoc, Category.assoc, assemble_over, (initial A a).property,
      (cylinder hμ a).property.2]

private theorem assemble_reflexive (second : context hμ a ⊗ verticalInterval ⟶ A.display.total)
    (restriction : (reflexive hμ a ▷ verticalInterval) ≫ second = fst Pt verticalInterval ≫ a.val) :
    (reflexive hμ a ▷ verticalInterval) ≫ assemble hμ A a second =
      fst Pt verticalInterval ≫ (initial A a).val := by
  have initialFiber : (initial A a).val ≫ fiberMap A = a.val :=
    (A.display_reindex A.display.proj).lift_fst _ _ _
  apply (A.display_reindex A.display.proj).hom_ext
  · rw [Category.assoc, Category.assoc, assemble_fiber, initialFiber, restriction]
  · rw [Category.assoc, Category.assoc, assemble_over, (initial A a).property, cylinder_reflexive]

/-- The same moving based path has two different geometric lifts starting
from the same section of the actual dependent display. Either terminal value
can be compared to the installed transport. -/
theorem moving_fiber :
    ∃ (A : RealizedTable μ μ Pt) (a : Section (ordinalSplit μ) A)
      (loop : Pt ⊗ verticalInterval ⟶ A.display.total) (z : Over (base hμ a) (𝟙 Pt)),
      let B := coefficient A
      let u := initial A a
      let moved := assemble hμ A a (cylinder hμ a).val
      let stationary := assemble hμ A a (fst _ verticalInterval ≫ base hμ a ≫ a.val)
      verticalEndpoint _ 0 ≫ moved = base hμ a ≫ u.val ∧
      verticalEndpoint _ 0 ≫ stationary = base hμ a ≫ u.val ∧
      (z.val ▷ verticalInterval) ≫ moved ≫ B.display.proj = loop ∧
      (z.val ▷ verticalInterval) ≫ stationary ≫ B.display.proj = loop ∧
      (z.val ▷ verticalInterval) ≫ moved ≫ fiberMap A = loop ∧
      (z.val ▷ verticalInterval) ≫ stationary ≫ fiberMap A = fst Pt verticalInterval ≫ a.val ∧
      (z.val ▷ verticalInterval) ≫ moved ≠ (z.val ▷ verticalInterval) ≫ stationary ∧
      RelativeVerticalPath (reflexive hμ a) B.display.proj (endpoint hμ a)
        (transported hμ a B u).val (verticalEndpoint _ 1 ≫ moved) ∧
      RelativeVerticalPath (reflexive hμ a) B.display.proj (endpoint hμ a)
        (transported hμ a B u).val (verticalEndpoint _ 1 ≫ stationary) := by
  obtain ⟨A, a, loop, different, over, start, _⟩ := VerticalControl.nonconstant_loop hμ
  let read := BasedPath.pathEquiv hμ a (𝟙 Pt)
  let z := read.symm
    ⟨loop, over.trans (Category.comp_id _).symm, start.trans (Category.id_comp _).symm⟩
  have reads : (z.val ▷ verticalInterval) ≫ (cylinder hμ a).val = loop :=
    (cylinder_at hμ a (𝟙 Pt) z).trans (congrArg Subtype.val (read.apply_symm_apply _))
  let c := fst (context hμ a) verticalInterval ≫ base hμ a ≫ a.val
  have fixedOnReflexive : (reflexive hμ a ▷ verticalInterval) ≫ c = fst Pt verticalInterval ≫ a.val := by
    dsimp only [c]
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc (reflexive hμ a),
      BasedPath.refl_base, Category.id_comp]
  have fixedOnTest : (z.val ▷ verticalInterval) ≫ c = fst Pt verticalInterval ≫ a.val := by
    dsimp only [c]
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc z.val, z.property,
      Category.id_comp]
  refine ⟨A, a, loop, z, ?_⟩
  intro B u moved stationary
  have movedFiber : (z.val ▷ verticalInterval) ≫ moved ≫ fiberMap A = loop := by
    change (z.val ▷ verticalInterval) ≫ assemble hμ A a (cylinder hμ a).val ≫ fiberMap A = loop
    rw [assemble_fiber, reads]
  have stationaryFiber :
      (z.val ▷ verticalInterval) ≫ stationary ≫ fiberMap A = fst Pt verticalInterval ≫ a.val := by
    change (z.val ▷ verticalInterval) ≫ assemble hμ A a c ≫ fiberMap A = _
    rw [assemble_fiber, fixedOnTest]
  refine ⟨assemble_start hμ A a _ (cylinder hμ a).property.2,
    assemble_start hμ A a c (verticalEndpoint_fst_assoc _ _ _), ?_, ?_,
    movedFiber, stationaryFiber, ?_, ?_, ?_⟩
  · change (z.val ▷ verticalInterval) ≫ assemble hμ A a (cylinder hμ a).val ≫
      (coefficient A).display.proj = loop
    rw [assemble_over, reads]
  · change (z.val ▷ verticalInterval) ≫ assemble hμ A a c ≫ (coefficient A).display.proj = loop
    rw [assemble_over, reads]
  · intro eq
    apply different
    rw [← movedFiber, ← stationaryFiber, ← Category.assoc, ← Category.assoc, eq]
  · exact compare_terminal hμ a B u moved (assemble_over hμ A a _)
      (assemble_reflexive hμ A a _ (cylinder_reflexive hμ a))
  · exact compare_terminal hμ a B u stationary (assemble_over hμ A a _)
      (assemble_reflexive hμ A a _ fixedOnReflexive)

end
end RzkBridge.BasedTransport.Tests

#print axioms RzkBridge.BasedTransport.cylinder_at
#print axioms RzkBridge.BasedTransport.cylinder_terminal
#print axioms RzkBridge.BasedTransport.transported_at
#print axioms RzkBridge.BasedTransport.transported_reflexive
#print axioms RzkBridge.BasedTransport.exists_cylinder_lift
#print axioms RzkBridge.BasedTransport.compare_terminal
#print axioms RzkBridge.BasedTransport.Tests.moving_fiber
