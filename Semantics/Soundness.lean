import RzkCore
import Semantics.CCTT

/-!
# Semantic Soundness Contract (`RzkCore` → `CCTTWithShapes`)

States the target soundness interface connecting syntactic derivations in
`RzkCore.Derivable` to semantic objects/morphisms in any `CCTTWithShapes` model.
-/

namespace Semantics

universe u v w

/--
Interpretation target for a `CCTTWithShapes` model equipped with a finite
universe stack of height `N`.
-/
structure ModelInterpretation (M : CCTTWithShapes.{u, v, w}) (limits : RzkCore.UniverseLimits) where
  universes : UniverseStack M limits.height
  interpCtx : RzkCore.Context → M.Ctx
  /-- Placeholder interpretation predicate to be refined as `RzkCore.Derivable` grows. -/
  soundJudgment : RzkCore.Judgment → Prop

/-- Soundness theorem statement: every `RzkCore` derivation holds in the model `M`. -/
def IsSoundModel {M : CCTTWithShapes.{u, v, w}} {limits : RzkCore.UniverseLimits}
    (I : ModelInterpretation M limits) : Prop :=
  ∀ {j : RzkCore.Judgment}, RzkCore.Derivable limits j → I.soundJudgment j

end Semantics
