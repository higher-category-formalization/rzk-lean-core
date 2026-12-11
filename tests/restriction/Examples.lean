import RzkCore.Restriction
import Semantics.Examples.HorizontalInterval

open RzkCore Semantics Semantics.ShapeContexts

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def U₀ : Expr := .univ .zero
private def γ : Context := ⟨[.interval], [], []⟩
private def afterA := γ.withTerm U₀
private def aftera := afterA.withTerm (.var 0)
private def face := Tope.eq (.var 0) .zero
private def R := Expr.restrict (.var 1) face (.var 0)
private def context := aftera.withTerm R
private def Rfull := Expr.restrict (.var 2) face (.var 1)
private def forgotten := Expr.coerce (.lam Rfull (.var 0)) (.var 2) (.var 0)

private theorem zero : limits.Allows .zero := ⟨trivial, by decide⟩
private theorem one : limits.Allows (.succ .zero) := ⟨trivial, by decide⟩
private theorem γChecked : CheckedContext limits γ := .boundedContext rfl .nil
private theorem AChecked : CheckedContext limits afterA :=
  .extendContext γChecked (.univForm γChecked one) rfl
private theorem aChecked : CheckedContext limits aftera :=
  .extendContext AChecked (.typeOfMember (.var (A := U₀) AChecked rfl) zero) rfl
private theorem ABefore : Derivable limits (.isType aftera (.var 1) .zero) :=
  .typeOfMember (.var (A := U₀) aChecked rfl) zero
private theorem aBefore : Derivable limits (.hasType aftera (.var 0) (.var 1)) :=
  .var (A := .var 0) aChecked rfl
private theorem Rform : Derivable limits (.isType aftera R .zero) :=
  .restrictForm ABefore (aBefore.assumeFace (φ := face) rfl)
private theorem contextChecked : CheckedContext limits context :=
  .extendContext aChecked Rform rfl
private theorem AForm : Derivable limits (.isType context (.var 2) .zero) :=
  .typeOfMember (.var (A := U₀) contextChecked rfl) zero
private theorem aTyped : Derivable limits (.hasType context (.var 1) (.var 2)) :=
  .var (A := .var 0) contextChecked rfl
private theorem restrictedVar : Derivable limits (.hasType context (.var 0) Rfull) :=
  .var (A := R) contextChecked rfl

example : Derivable limits (.hasType aftera (.var 0) R) :=
  .restrictSelf ABefore aBefore rfl

-- An empty intersection still gives a context for the declarative boundary.
example : Derivable limits (.hasType (aftera.withFace (.eq (.var 0) .one)) (.var 0) R) :=
  .restrictSelf (ABefore.assumeFace (φ := .eq (.var 0) .one) rfl)
    (aBefore.assumeFace (φ := .eq (.var 0) .one) rfl) rfl

example : Derivable limits (.subType aftera R (.var 1) (.lam R (.var 0))) :=
  .restrictForget Rform

example : Derivable limits (.hasType context forgotten (.var 2)) :=
  Derivable.restrictForgetApply AForm (aTyped.assumeFace (φ := face) rfl) restrictedVar

-- The boundary in this formation uses a shape application whose guard is
-- discharged by the newly assumed face.
private def guardedSection := Expr.shapeLam .interval face (.var 1)
private theorem guardedTyping : Derivable limits
    (.hasType context guardedSection (.shapePi .interval face (.var 2))) :=
  .shapeLam contextChecked
    ((AForm.substCube (CubeSubst.weaken .interval context.cubes)).assumeFace (φ := face) rfl)
    ((aTyped.substCube (CubeSubst.weaken .interval context.cubes)).assumeFace (φ := face) rfl)

example : Derivable limits
    (.isType context (.restrict (.var 2) face (.shapeApp guardedSection (.var 0))) .zero) := by
  apply Derivable.restrictForm AForm
  exact .shapeApp (.var rfl) (guardedTyping.assumeFace (φ := face) rfl)
    (.assume (List.mem_cons_self ..))

private theorem active : Derivable limits (.convTerm (context.withFace face) forgotten (.var 1) (.var 2)) := by
  have aLocal := aTyped.assumeFace (φ := face) rfl
  exact .restrictBoundary (AForm.assumeFace (φ := face) rfl) (aLocal.assumeFace (φ := face) rfl)
    (restrictedVar.assumeFace (φ := face) rfl) (.assume (List.mem_cons_self ..))

example : Derivable limits (.convTerm ((context.withFace face).withTerm U₀)
    (.coerce (.lam (.restrict (.var 3) face (.var 2)) (.var 0)) (.var 3) (.var 1))
    (.var 2) (.var 3)) :=
  active.weakenTerm (.univForm active.checkedContext one) rfl

private def atZero : CubeSubst [] [.interval] := CubeSubst.single (Ξ := []) .zero

example : Derivable limits (.convTerm (context.substCube atZero) (forgotten.substCube atZero)
    (.var 1) (.var 2)) := by
  apply (active.substCube atZero).refineTopes (Ψ := []) rfl
  intro φ hφ
  change φ ∈ [.eq .zero .zero] at hφ
  have he : φ = .eq .zero .zero := List.mem_singleton.mp hφ
  subst φ
  exact .eqRefl

private def emptyPoint : Points (horizontalInterval.diagram.obj 0 0) [] :=
  ⟨fun _ => .star, fun _ => .star⟩

private def onePoint := reindex horizontalInterval (CubeSubst.single (Ξ := []) .one) emptyPoint

private theorem holdsAtOne {φ : Tope} (h : TopeEntails context.cubes context.topes φ) :
    holds horizontalInterval onePoint.1 φ :=
  entails_sound horizontalInterval h onePoint (by
    intro ψ hψ
    change ψ ∈ ([] : TopeCtx) at hψ
    cases hψ)

private theorem noEntailment : ¬ TopeEntails context.cubes context.topes face := by
  intro h
  have hs := holdsAtOne h
  change Value.point (horizontalInterval.one 0 0) = .point (horizontalInterval.zero 0 0) at hs
  exact horizontalInterval.zero_ne_one 0 0 (Value.point.inj hs).symm

example : ¬ Derivable limits (.convTerm context forgotten (.var 1) (.var 2)) := by
  intro h
  change Derivable limits (.convTerm context
    (.coerce (.lam (.restrict (.var 2) face (.var 1)) (.var 0)) (.var 2) (.var 0)) (.var 1) (.var 2)) at h
  cases h with
  | restrictBoundary _ _ _ hφ => exact noEntailment hφ
  | termEqOfBot _ _ hb => exact holdsAtOne hb

#print axioms Derivable.restrictSelf
#print axioms Derivable.restrictForgetApply
#print axioms Derivable.restrictBoundaryRhs
#print axioms Derivable.substTerm
#print axioms Derivable.reindexCube
#print axioms Derivable.no_univ_self
