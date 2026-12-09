/-!
# Universe Expressions and Constraints for Stratified Rzk Core

Object-level universe hierarchy `U_0 : U_1 : U_2 : ...` for Rzk Core,
decoupled from Lean's meta-level universe parameters and from the
meta-theoretic parameter layer (MPL).
-/

namespace RzkCore

/-- Object-level universe level expressions in Rzk Core. -/
inductive Level where
  | zero : Level
  | succ : Level → Level
  | max : Level → Level → Level
  | var : Nat → Level
  deriving Repr, DecidableEq

/-- Universe constraints emitted during elaboration and checked by the core verifier. -/
inductive LevelConstraint where
  | le : Level → Level → LevelConstraint
  | eq : Level → Level → LevelConstraint
  deriving Repr, DecidableEq

/-- Evaluate a universe level expression under a finite valuation `Nat → Nat`. -/
def Level.eval (ρ : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ l => l.eval ρ + 1
  | .max l₁ l₂ => Nat.max (l₁.eval ρ) (l₂.eval ρ)
  | .var i => ρ i

/-- Satisfaction of a single universe constraint under valuation `ρ`. -/
def LevelConstraint.holds (ρ : Nat → Nat) : LevelConstraint → Prop
  | .le l₁ l₂ => l₁.eval ρ ≤ l₂.eval ρ
  | .eq l₁ l₂ => l₁.eval ρ = l₂.eval ρ

/-- Decide satisfaction of a single universe constraint under valuation `ρ`. -/
def LevelConstraint.check (ρ : Nat → Nat) : LevelConstraint → Bool
  | .le l₁ l₂ => decide (l₁.eval ρ ≤ l₂.eval ρ)
  | .eq l₁ l₂ => decide (l₁.eval ρ = l₂.eval ρ)

theorem LevelConstraint.check_sound {ρ : Nat → Nat} {c : LevelConstraint}
    (h : c.check ρ = true) : c.holds ρ := by
  cases c with
  | le l₁ l₂ => simpa [check, holds] using h
  | eq l₁ l₂ => simpa [check, holds] using h

end RzkCore
