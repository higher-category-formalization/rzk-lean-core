import RzkCore.Bounded

open RzkCore

private def limits : UniverseLimits := ⟨0, fun _ => 0, 1⟩
private def context : Context := ⟨[], [], []⟩

example : Derivable limits (.isType context (.univ .zero) (.succ .zero)) :=
  Derivable.univForm ⟨rfl, .nil⟩ ⟨trivial, by decide⟩
