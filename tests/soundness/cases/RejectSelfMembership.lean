import RzkCore.Bounded

open RzkCore

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def context : Context := ⟨[], [], []⟩

example : Derivable limits (.hasType context (.univ .zero) (.univ .zero)) := by
  have atSuccessor : Derivable limits (.hasType context (.univ .zero) (.univ (.succ .zero))) :=
    .universeMember (.boundedContext rfl .nil) ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)
  exact atSuccessor
