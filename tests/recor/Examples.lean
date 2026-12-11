import RzkCore.TopeElimination
import Semantics.Examples.HorizontalInterval

open RzkCore Semantics Semantics.ShapeContexts

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def U₀ : Expr := .univ .zero
private def left : Tope := .eq (.var 0) .zero
private def right : Tope := .eq (.var 0) .one
private def cover := Tope.disj left right
private def interval : Context := ⟨[.interval], [cover], []⟩
private def afterA := interval.withTerm U₀
private def aftera := afterA.withTerm (.var 0)
private def Γ := aftera.withTerm (.var 1)
private def choice : Expr := .recOr left (.var 1) right (.var 0)

private theorem zero : limits.Allows .zero := ⟨trivial, by decide⟩
private theorem one : limits.Allows (.succ .zero) := ⟨trivial, by decide⟩
private theorem intervalChecked : CheckedContext limits interval := .boundedContext rfl .nil
private theorem AChecked : CheckedContext limits afterA :=
  .extendContext intervalChecked (.univForm intervalChecked one) rfl
private theorem aChecked : CheckedContext limits aftera :=
  .extendContext AChecked (.typeOfMember (.var (A := U₀) AChecked rfl) zero) rfl
private theorem checked : CheckedContext limits Γ :=
  .extendContext aChecked (.typeOfMember (.var (A := U₀) aChecked rfl) zero) rfl

private theorem AForm : Derivable limits (.isType Γ (.var 2) .zero) :=
  .typeOfMember (.var (A := U₀) checked rfl) zero
private theorem aTyped : Derivable limits (.hasType Γ (.var 1) (.var 2)) :=
  .var (A := .var 0) checked rfl
private theorem bTyped : Derivable limits (.hasType Γ (.var 0) (.var 2)) :=
  .var (A := .var 1) checked rfl

private theorem emptyOverlap : TopeEntails Γ.cubes ((Γ.withFace left).withFace right).topes .bot :=
  verifyTopeCert_sound (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl

private theorem typed : Derivable limits (.hasType Γ choice (.var 2)) := by
  have aLeft := aTyped.assumeFace (φ := left) rfl
  have bRight := bTyped.assumeFace (φ := right) rfl
  have bOverlap := (bTyped.assumeFace (φ := left) rfl).assumeFace (φ := right) rfl
  exact .recOrOfCert (c := .assume 0) AForm aLeft bRight
    (.termEqOfBot (aLeft.assumeFace (φ := right) rfl) bOverlap emptyOverlap) rfl

private theorem betaLeft : Derivable limits (.convTerm (Γ.withFace left) choice (.var 1) (.var 2)) :=
  .recOrBetaLeft (typed.assumeFace (φ := left) rfl)
    ((aTyped.assumeFace (φ := left) rfl).assumeFace (φ := left) rfl)
    (.assume (List.mem_cons_self ..))

example : Derivable limits (.convTerm (Γ.withFace right) choice (.var 0) (.var 2)) :=
  .recOrBetaRight (typed.assumeFace (φ := right) rfl)
    ((bTyped.assumeFace (φ := right) rfl).assumeFace (φ := right) rfl)
    (.assume (List.mem_cons_self ..))

private def atZero : CubeSubst [] [.interval] := CubeSubst.single (Ξ := []) .zero

example : Derivable limits (.convTerm ((Γ.withFace left).substCube atZero)
    (.recOr (.eq .zero .zero) (.var 1) (.eq .zero .one) (.var 0)) (.var 1) (.var 2)) :=
  betaLeft.substCube atZero

example : Derivable limits (.convTerm ((Γ.withFace left).withTerm U₀)
    (.recOr left (.var 2) right (.var 1)) (.var 2) (.var 3)) :=
  betaLeft.weakenTerm (.univForm betaLeft.checkedContext one) rfl

private def emptyPoint : Points (horizontalInterval.diagram.obj 0 0) [] :=
  ⟨fun _ => .star, fun _ => .star⟩
private def onePoint := reindex horizontalInterval (CubeSubst.single (Ξ := []) .one) emptyPoint

private theorem rightHeld : holds horizontalInterval onePoint.1 right := rfl

private theorem coverHeld : satisfies horizontalInterval onePoint Γ.topes := by
  intro φ hφ
  change φ ∈ [cover] at hφ
  obtain rfl := List.mem_singleton.mp hφ
  exact Or.inr rightHeld

private theorem noLeft : ¬ TopeEntails Γ.cubes Γ.topes left := by
  intro h
  have he := entails_sound horizontalInterval h onePoint coverHeld
  change Value.point (horizontalInterval.one 0 0) = .point (horizontalInterval.zero 0 0) at he
  exact horizontalInterval.zero_ne_one 0 0 (Value.point.inj he).symm

-- Coverage alone does not authorize the left result.
example : ¬ Derivable limits (.convTerm Γ choice (.var 1) (.var 2)) := by
  intro h
  change Derivable limits (.convTerm Γ (.recOr left (.var 1) right (.var 0)) (.var 1) (.var 2)) at h
  cases h with
  | recOrBetaLeft _ _ hφ => exact noLeft hφ
  | termEqOfBot _ _ hb => exact entails_sound horizontalInterval hb onePoint coverHeld

-- Distinct variables cannot provide the overlap equality on a true face.
example : ¬ Derivable limits (.convTerm ((Γ.withFace .top).withFace .top) (.var 1) (.var 0) (.var 2)) := by
  intro h
  cases h with
  | termEqOfBot _ _ hb =>
      exact entails_sound horizontalInterval hb onePoint (by
        intro φ hφ
        change φ ∈ [.top, .top, cover] at hφ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl
        · trivial
        · trivial
        · exact Or.inr rightHeld)

private def edge : Points (horizontalInterval.diagram.obj 1 0) [.interval] :=
  ⟨fun | 0 => .point (SimplexHom.id 1) | _ + 1 => .star, fun i => by
    cases i
    · exact .point _
    · exact .star⟩

-- The two endpoints alone do not cover an unrestricted interval.
example : ¬ TopeEntails [.interval] [] cover := by
  intro h
  have he := entails_sound horizontalInterval h edge (by simp [satisfies])
  rcases he with h₀ | h₁
  · have hEnd := congrArg (fun a : SimplexHom 1 1 => a.toFun 1) (Value.point.inj h₀)
    change (1 : Fin 2) = 0 at hEnd
    contradiction
  · have hStart := congrArg (fun a : SimplexHom 1 1 => a.toFun 0) (Value.point.inj h₁)
    change (0 : Fin 2) = 1 at hStart
    contradiction

#print axioms Derivable.recOrOfCert
#print axioms Derivable.reindexCube
#print axioms Derivable.substTerm
