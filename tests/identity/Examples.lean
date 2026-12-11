import RzkCore.Identity
import Semantics.Examples.HorizontalInterval

open RzkCore Semantics Semantics.ShapeContexts

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def emptyContext : Context := ⟨[], [], []⟩
private def U₀ : Expr := .univ .zero
private def aftera := emptyContext.withTerm U₀
private def aftery := aftera.withTerm U₀
private def afterd := aftery.withTerm (.var 1)
private def Γ := afterd.withTerm (.id U₀ (.var 2) (.var 1))

private theorem zero : limits.Allows .zero := ⟨trivial, by decide⟩
private theorem one : limits.Allows (.succ .zero) := ⟨trivial, by decide⟩
private theorem emptyChecked : CheckedContext limits emptyContext := .boundedContext rfl .nil
private theorem aChecked : CheckedContext limits aftera :=
  .extendContext emptyChecked (.univForm emptyChecked one) rfl
private theorem yChecked : CheckedContext limits aftery :=
  .extendContext aChecked (.univForm aChecked one) rfl
private theorem dChecked : CheckedContext limits afterd :=
  .extendContext yChecked (.typeOfMember (.var (A := U₀) yChecked rfl) zero) rfl
private theorem checked : CheckedContext limits Γ :=
  .extendContext dChecked
    (.idForm (.univForm dChecked one) (.var (A := U₀) dChecked rfl) (.var (A := U₀) dChecked rfl)) rfl

private theorem domain : Derivable limits (.isType Γ U₀ (.succ .zero)) := .univForm checked one
private theorem anchor : Derivable limits (.hasType Γ (.var 3) U₀) := .var (A := U₀) checked rfl
private theorem endpoint : Derivable limits (.hasType Γ (.var 2) U₀) := .var (A := U₀) checked rfl
private theorem path : Derivable limits (.hasType Γ (.var 0) (.id U₀ (.var 3) (.var 2))) :=
  .var (A := .id U₀ (.var 2) (.var 1)) checked rfl
private theorem startValue : Derivable limits (.hasType Γ (.var 1) (.var 3)) :=
  .var (A := .var 1) checked rfl
private theorem pathBinder : Derivable limits
    (.isType (Γ.withTerm U₀) (U₀.pathBinder (.var 3)) (.succ .zero)) :=
  Derivable.idPathBinder domain anchor rfl
private theorem motiveContext : CheckedContext limits (Γ.withPath U₀ (.var 3)) :=
  .extendContext (.extendContext checked domain rfl) pathBinder rfl

-- The motive is B(y,p) = y. The endpoint is older than the path in the binder.
private theorem family : Derivable limits (.isType (Γ.withPath U₀ (.var 3)) (.var 1) .zero) :=
  .typeOfMember (.var (A := U₀) motiveContext rfl) zero

example : Derivable limits (.isType Γ (.var 2) .zero) :=
  Derivable.idMotiveInstance pathBinder rfl family endpoint path rfl rfl

private theorem transport :
    Derivable limits (.hasType Γ (.idElim U₀ (.var 3) (.var 1) (.var 1) (.var 2) (.var 0)) (.var 2)) :=
  .idElim domain anchor pathBinder family startValue endpoint path

example : Derivable limits (.hasType (Γ.withTerm U₀)
    (.idElim U₀ (.var 4) (.var 1) (.var 2) (.var 3) (.var 1)) (.var 3)) :=
  transport.weakenTerm domain rfl

example : Derivable limits (.convTerm Γ
    (.idElim U₀ (.var 3) (.var 1) (.var 1) (.var 3) (.refl (.var 3))) (.var 1) (.var 3)) :=
  .idBeta domain anchor pathBinder family startValue

-- The motive can be formed at a classifier higher than the identity's domain.
example : Derivable limits (.hasType emptyContext (.idElim .unitType .unit U₀ .unitType .unit (.refl .unit)) U₀) := by
  have A := Derivable.unitForm emptyChecked zero
  have a := Derivable.unitIntro emptyChecked zero
  have binder := Derivable.idPathBinder A a rfl
  have motive := Derivable.extendContext (.extendContext emptyChecked A rfl) binder rfl
  exact .idElim A a binder (.univForm motive one) (.memberOfType A) a (.idRefl A a)

-- A path does not give judgmental equality of its endpoint types.
example : ¬ Derivable limits (.convTerm Γ (.var 3) (.var 2) U₀) := by
  intro h
  cases h with
  | termEqOfBot _ _ contradictionProof =>
      let ρ : Points (horizontalInterval.diagram.obj 0 0) [] :=
        ⟨fun _ => .star, fun _ => .star⟩
      exact entails_sound horizontalInterval contradictionProof ρ (by
        intro φ hφ
        change φ ∈ ([] : TopeCtx) at hφ
        cases hφ)

#print axioms Derivable.idPathBinder
#print axioms Derivable.idMotiveInstance
#print axioms Derivable.reindexCube
#print axioms Derivable.substTerm
