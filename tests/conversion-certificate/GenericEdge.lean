import Semantics.Examples.HorizontalInterval
import Semantics.ProductSections

/-!
An endpoint-only shortcut loses the label of a nonconstant edge.
These are actual bisimplicial maps out of the model's horizontal interval.
-/

namespace GenericEdge

open Semantics

private abbrev I := horizontalInterval.diagram

/-- A varying binary chain carries one of two parallel edges. Constant
chains have no label. -/
private def Varies {p} (a : SimplexHom p 1) : Prop :=
  ∃ i j, a.toFun i ≠ a.toFun j

private structure Chain (p : Nat) where
  vertices : SimplexHom p 1
  edge : Varies vertices → Bool

private def parallel : BisimplicialSet where
  obj p _ := Chain p
  map f _ a := ⟨a.vertices.comp f, fun h => a.edge (by
    obtain ⟨i, j, e⟩ := h
    exact ⟨f.toFun i, f.toFun j, e⟩)⟩

private theorem diagram : parallel.IsDiagram where
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

private def arrow (b : Bool) : BisimplicialHom I parallel where
  app _ _ a := ⟨a, fun _ => b⟩
  naturality _ _ _ := rfl

private theorem constant {p q} (a : SimplexHom p 1) (h : ¬ Varies a) :
    (arrow false).app p q a = (arrow true).app p q a := by
  have e : (fun _ : Varies a => false) = fun _ => true :=
    funext fun v => (h v).elim
  exact congrArg (Chain.mk a) e

example (p q) : (arrow false).app p q (horizontalInterval.zero p q) =
    (arrow true).app p q (horizontalInterval.zero p q) := by
  apply constant
  rintro ⟨i, j, h⟩
  exact h rfl

example (p q) : (arrow false).app p q (horizontalInterval.one p q) =
    (arrow true).app p q (horizontalInterval.one p q) := by
  apply constant
  rintro ⟨i, j, h⟩
  exact h rfl

theorem vertices (q) (a : I.obj 0 q) :
    (arrow false).app 0 q a = (arrow true).app 0 q a := by
  apply constant
  rintro ⟨i, j, h⟩
  exact h (congrArg (SimplexHom.toFun a) (Fin.ext (by omega)))

theorem distinct : arrow false ≠ arrow true := by
  intro e
  have eq := congrArg (fun f : BisimplicialHom I parallel =>
    f.app 1 0 (SimplexHom.id 1)) e
  have test : Varies (SimplexHom.id 1) := ⟨0, 1, by decide⟩
  have h : (fun _ : Varies (SimplexHom.id 1) => false) = fun _ => true := by
    change Chain.mk (SimplexHom.id 1) (fun _ => false) =
      Chain.mk (SimplexHom.id 1) (fun _ => true) at eq
    exact eq_of_heq (Chain.mk.inj eq).2
  exact Bool.false_ne_true (congrFun h test)

/-- Comparison at the generic edge detects the entire map. -/
theorem generic {X : BisimplicialSet} {u v : BisimplicialHom I X} :
    u.app 1 0 (SimplexHom.id 1) = v.app 1 0 (SimplexHom.id 1) ↔ u = v := by
  refine ⟨fun e => ?_, fun h => h ▸ rfl⟩
  apply BisimplicialHom.ext
  intro p q a
  let z : SimplexHom q 0 := ⟨fun _ => 0, fun _ => Nat.le_refl _⟩
  exact (u.naturality a z (SimplexHom.id 1)).trans
    ((congrArg (X.map a z) e).trans (v.naturality a z (SimplexHom.id 1)).symm)

#print axioms diagram
#print axioms vertices
#print axioms distinct
#print axioms generic

end GenericEdge
