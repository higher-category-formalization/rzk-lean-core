import Semantics.Examples.HorizontalInterval

open RzkCore Semantics Semantics.ShapeContexts

private def Ξ : CubeCtx := [.interval, .interval]
private def ltFace : Tope := .le (.var 0) (.var 1)
private def gtFace : Tope := .le (.var 1) (.var 0)
private def cover : Tope := .disj ltFace gtFace

example {p q} (ρ : Points (horizontalInterval.diagram.obj p q) Ξ) :
    holds horizontalInterval ρ.1 cover :=
  certificate_sound horizontalInterval (c := .leTotal) (Φ := []) rfl ρ (by simp [satisfies])

private def emptyPoint : Points (horizontalInterval.diagram.obj 0 0) [] :=
  ⟨fun _ => .star, fun _ => .star⟩

private def risingSubst : CubeSubst [] Ξ :=
  CubeSubst.cons .zero (CubeSubst.cons .one (CubeSubst.empty []))

private def risingPoint : Points (horizontalInterval.diagram.obj 0 0) Ξ :=
  reindex horizontalInterval risingSubst emptyPoint

private def swap : CubeSubst Ξ Ξ :=
  CubeSubst.cons (.var (i := 1) rfl) (CubeSubst.cons (.var (i := 0) rfl) (CubeSubst.empty Ξ))

private theorem risingLeft : holds horizontalInterval risingPoint.1 ltFace :=
  (holds_le_iff horizontalInterval (p := 0) (q := 0) (r := .var 0) (s := .var 1)
    (ρ := risingPoint.1) rfl rfl).mpr (horizontalInterval.zero_le _)

private theorem risingRight : ¬ holds horizontalInterval risingPoint.1 gtFace := by
  intro h
  have hOrder := (holds_le_iff horizontalInterval (p := 0) (q := 0) (r := .var 1) (s := .var 0)
    (ρ := risingPoint.1) rfl rfl).mp h
  have atVertex := hOrder (0 : Fin 1)
  change (1 : Fin 2) ≤ 0 at atVertex
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) atVertex

-- Each face has a point outside the other one.
example : holds horizontalInterval (reindex horizontalInterval swap risingPoint).1 gtFace ∧
    ¬ holds horizontalInterval (reindex horizontalInterval swap risingPoint).1 ltFace :=
  ⟨(holds_subst horizontalInterval swap risingPoint (φ := gtFace) rfl).mp risingLeft,
    fun h => risingRight ((holds_subst horizontalInterval swap risingPoint (φ := ltFace) rfl).mpr h)⟩

private def endpoints : TopeCtx := [.le (.var 0) .zero, .le .one (.var 0)]

example {p q} (ρ : Points (horizontalInterval.diagram.obj p q) [.interval]) :
    ¬ (topeContext horizontalInterval endpoints).holds ρ :=
  fun h => certificate_sound horizontalInterval (ψ := .bot)
    (c := TopeTests.endpointContradictionCert) rfl ρ h

private def edge : Points (horizontalInterval.diagram.obj 1 0) [.interval] :=
  ⟨fun | 0 => .point (SimplexHom.id 1) | _ + 1 => .star, fun i => by
    cases i
    · exact .point _
    · exact .star⟩

-- Both endpoints are proper faces. Their union misses the nondegenerate edge.
example : ¬ holds horizontalInterval edge.1 (.disj (.eq (.var 0) .zero) (.eq (.var 0) .one)) := by
  intro h
  rcases h with h | h
  · have he := congrArg (fun a : SimplexHom 1 1 => a.toFun 1) (Value.point.inj h)
    change (1 : Fin 2) = 0 at he
    contradiction
  · have he := congrArg (fun a : SimplexHom 1 1 => a.toFun 0) (Value.point.inj h)
    change (0 : Fin 2) = 1 at he
    contradiction

-- A face inside an already restricted domain is the intersection, and its
-- comparison after substitution is the base-changed intersection.
example (ρ : Points (horizontalInterval.diagram.obj 0 0) Ξ) :
    (topeContext horizontalInterval [ltFace, gtFace]).holds (reindex horizontalInterval swap ρ) ↔
      (((topeSubobject horizontalInterval (ltFace.subst swap)).inter
        (topeContext horizontalInterval [gtFace.subst swap])).holds ρ) := by
  have hs : [ltFace, gtFace].all (Tope.checkScope Ξ) = true := rfl
  exact (context_pullback horizontalInterval swap hs ρ).trans
    (guard_inter horizontalInterval (ltFace.subst swap) [gtFace.subst swap])

#print axioms horizontalInterval
#print axioms cubeDiagram_laws
#print axioms reindex_comp
#print axioms entails_sound
#print axioms certificate_sound
#print axioms context_pullback
#print axioms Subobject.pullback_lift_unique
#print axioms ShapeRealization.valid_context_base
