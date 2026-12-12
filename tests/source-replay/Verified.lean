import RzkCore.Verify
import Semantics.Soundness

/-!
Fast kernel controls, separate from the complete source replay in
tools/final-object/Replay.lean.
-/

open RzkCore RzkCore.Verify

namespace TestVerified

private def Γ : Context := ⟨[], [], []⟩
private def l := Level.var 0
private def k := Level.succ l
private def U := Expr.univ l
private def x := Expr.var 0
private def Δ := Γ.withTerm U
private def goal := Judgment.hasType Γ (.lam U x) (.pi U U)

private def steps : Array Step := #[
  ⟨Γ, .base, []⟩,
  ⟨Γ, .universe l, [0]⟩,
  ⟨Δ, .extend U k, [0, 1]⟩,
  ⟨Δ, .universe l, [2]⟩,
  ⟨Δ, .var 0 U, [2]⟩,
  ⟨Γ, .lam U U x k k, [1, 3, 4]⟩
]

theorem universeFormation : Derivable limits (.isType Γ U k) :=
  (checker limits).sound (c := ⟨#[⟨Γ, .base, []⟩, ⟨Γ, .universe l, [0]⟩], 1⟩) rfl

#guard (checker limits).verify goal ⟨steps, 5⟩

private def altered (n : Nat) (xs : List Nat) : Certificate :=
  ⟨steps.modify n fun s => {s with children := xs}, 5⟩

-- A future row, a self-loop, wrong scope, and an extra premise.
#guard !((checker limits).verify goal (altered 1 [2]))
#guard !((checker limits).verify goal (altered 2 [0, 2]))
#guard !((checker limits).verify goal (altered 5 [1, 1, 4]))
#guard !((checker limits).verify goal (altered 5 [1, 3, 4, 0]))
#guard !((checker limits).verify goal ⟨steps, 6⟩)
#guard !((checker {limits with arity := 0}).verify goal ⟨steps, 5⟩)
#guard !((checker {limits with height := 1}).verify goal ⟨steps, 5⟩)
#guard !((checker {limits with valuation := fun _ => 2}).verify goal ⟨steps, 5⟩)
#guard !((checker limits).verify (.hasType Γ (.lam U x) U) ⟨steps, 5⟩)

private def higher : Level := .succ k
private def liftSteps : Array Step := #[
  ⟨Γ, .base, []⟩, ⟨Γ, .universe l, [0]⟩, ⟨Γ, .raiseType U k higher, [1]⟩,
  ⟨Γ, .encode U k, [1]⟩, ⟨Γ, .raiseMember U k higher, [3]⟩
]

#guard (checker limits).verify (.isType Γ U higher) ⟨liftSteps, 2⟩
#guard (checker limits).verify (.hasType Γ U (.univ higher)) ⟨liftSteps, 4⟩
#guard !((checker limits).verify (.hasType Γ U (.univ l))
  ⟨liftSteps.push ⟨Γ, .raiseMember U k l, [3]⟩, 5⟩)
#guard !((checker limits).verify (.isType Γ U l)
  ⟨liftSteps.push ⟨Γ, .raiseType U k l, [1]⟩, 5⟩)
#guard !((checker limits).verify (.isType Γ (.univ .zero) higher) ⟨liftSteps, 2⟩)

-- Type-check the consumer interface with the precise same prepared goal.
-- This example requires a sound model, it does not construct one.
example {i : SourceFiles.Input} {p : SourceReplay.Plan} {r s : SourceReplay.Request}
    {c : Program} {ds : List CheckedDeclaration}
    (src : SourceReplay.prepare i p = some s) (ok : Verify.run i p r c = .ok ds)
    {M : Semantics.CCTTWithShapes} {I : Semantics.ModelInterpretation M limits}
    (sound : Semantics.IsSoundModel I) : I.Valid s.root.goal :=
  sound ((run_sound ok).prepared src).2

#print axioms universeFormation
#print axioms ConversionRule.plan
#print axioms Verify.replay
#print axioms Verify.checker
#print axioms Verify.declarationVerifier
#print axioms Verify.verify
#print axioms Verify.run_sound
#print axioms Verified.support
#print axioms Verified.prepared

end TestVerified
