import RzkCore.FaceAdmission
import Semantics.Examples.HorizontalInterval

/-!
# Consistency of ordinary source guards

The horizontal interval realizes a point of the empty cube context.
Use it to rule out a closed proof of the false tope.
-/

namespace RzkCore.FullVerify

open Semantics Semantics.ShapeContexts

/-- Each admitted face is consistent with the ambient hypotheses whenever
the ambient context is consistent. A purported contradiction would pull
back along its closed witness to a contradiction at the empty point. -/
theorem Admission.notDisjoint {Γ : Context} {faces : List Tope} {φ : Tope}
    (h : Admission.Valid Γ faces) (consistent : ¬ TopeEntails Γ.cubes Γ.topes .bot)
    (mem : φ ∈ faces) : ¬ TopeEntails Γ.cubes (φ :: Γ.topes) .bot := by
  obtain ⟨σ, witness⟩ := h.resolve_left consistent φ mem
  intro disjoint
  have impossible : TopeEntails [] [] .bot := by
    refine (disjoint.subst σ).refine ?_
    intro ψ hm
    obtain ⟨χ, present, rfl⟩ := List.mem_map.mp hm
    exact witness χ present
  let p : Points (horizontalInterval.diagram.obj 0 0) [] :=
    ⟨fun _ => .star, fun _ => .star⟩
  exact entails_sound horizontalInterval impossible p (by simp [satisfies])

end RzkCore.FullVerify
