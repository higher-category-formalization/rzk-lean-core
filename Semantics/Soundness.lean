import Semantics.Validity

/-!
# Semantic Soundness Contract (`RzkCore` → `CCTTWithShapes`)

States the target soundness interface connecting syntactic derivations in
`RzkCore.Derivable` to semantic objects/morphisms in any `CCTTWithShapes` model.
-/

namespace Semantics

universe u v w

/--
Interpretation target for a `CCTTWithShapes` model with partial semantic data
at the level bounds of the judgments it interprets.
-/
abbrev ModelInterpretation (M : CCTTWithShapes.{u, v, w}) (limits : RzkCore.UniverseLimits) :=
  PartialInterpretation M limits

/-- The fundamental soundness obligation for a model's derived validity predicate. -/
def IsSoundModel {M : CCTTWithShapes.{u, v, w}} {limits : RzkCore.UniverseLimits}
    (I : ModelInterpretation M limits) : Prop :=
  ∀ {j : RzkCore.Judgment}, RzkCore.Derivable limits j → I.Valid j

end Semantics
