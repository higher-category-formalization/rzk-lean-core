import RzkCore.Universe

/-!
# Scoped level constraints and finite universe bounds

A batch has `arity` level variables, a fixed valuation `ρ`, finitely many
constraints, and an inventory of the level expressions used by its consumer.
Only indices below `arity` are in scope for the total function `ρ`. Constraint
satisfaction is at that valuation. The height bounds the supplied inventory,
including any successor levels required by universe formation. A consumer
checking a derivation must collect the levels used by its premises and dependencies.
-/

namespace RzkCore

/-- Every variable in a level expression is declared among the first `arity` indices. -/
def Level.WellScoped (arity : Nat) : Level → Prop
  | .zero => True
  | .succ l => l.WellScoped arity
  | .max l m => l.WellScoped arity ∧ m.WellScoped arity
  | .var i => i < arity

/-- Executable level-variable scope check. -/
def Level.checkScope (arity : Nat) : Level → Bool
  | .zero => true
  | .succ l => l.checkScope arity
  | .max l m => l.checkScope arity && m.checkScope arity
  | .var i => decide (i < arity)

theorem Level.checkScope_iff {arity : Nat} {l : Level} :
    l.checkScope arity = true ↔ l.WellScoped arity := by
  induction l <;> simp_all [checkScope, WellScoped]

/-- Both operands of a level constraint must be in scope. -/
def LevelConstraint.WellScoped (arity : Nat) : LevelConstraint → Prop
  | .le l m | .eq l m => l.WellScoped arity ∧ m.WellScoped arity

/-- Executable scope check for both operands of a level constraint. -/
def LevelConstraint.checkScope (arity : Nat) : LevelConstraint → Bool
  | .le l m | .eq l m => l.checkScope arity && m.checkScope arity

theorem LevelConstraint.checkScope_iff {arity : Nat} {c : LevelConstraint} :
    c.checkScope arity = true ↔ c.WellScoped arity := by
  cases c <;> simp [checkScope, WellScoped, Level.checkScope_iff]

/-- The listed levels denote indices in a universe stack indexed by `Fin height`. -/
def LevelsFit (ρ : Nat → Nat) (height : Nat) (levels : List Level) : Prop :=
  ∀ l ∈ levels, l.eval ρ < height

/-- Scope and evaluate the constraints and check the strict bound on every supplied level. -/
def checkUniverseBounds (arity : Nat) (ρ : Nat → Nat) (constraints : List LevelConstraint)
    (height : Nat) (levels : List Level) : Bool :=
  constraints.all (fun c => c.checkScope arity && c.check ρ) &&
    levels.all (fun l => l.checkScope arity && decide (l.eval ρ < height))

/-- The checker characterizes scope, satisfaction at `ρ`, and the supplied inventory's bounds. -/
theorem checkUniverseBounds_iff {arity height : Nat} {ρ : Nat → Nat}
    {constraints : List LevelConstraint} {levels : List Level} :
    checkUniverseBounds arity ρ constraints height levels = true ↔
      (∀ c ∈ constraints, c.WellScoped arity ∧ c.holds ρ) ∧
      (∀ l ∈ levels, l.WellScoped arity) ∧ LevelsFit ρ height levels := by
  have check_iff (c : LevelConstraint) : c.check ρ = true ↔ c.holds ρ := by
    exact ⟨LevelConstraint.check_sound, by cases c <;> simp [LevelConstraint.check,
      LevelConstraint.holds]⟩
  simp only [checkUniverseBounds, Bool.and_eq_true, List.all_eq_true,
    LevelConstraint.checkScope_iff, Level.checkScope_iff, check_iff, decide_eq_true_eq, LevelsFit]
  constructor
  · rintro ⟨hc, hl⟩
    exact ⟨hc, fun l hm => (hl l hm).1, fun l hm => (hl l hm).2⟩
  · rintro ⟨hc, hscope, hfit⟩
    exact ⟨hc, fun l hm => ⟨hscope l hm, hfit l hm⟩⟩

/-- Increasing the stack height retains every index already in the stack. -/
theorem LevelsFit.mono {ρ : Nat → Nat} {height height' : Nat} {levels : List Level}
    (h : LevelsFit ρ height levels) (hle : height ≤ height') : LevelsFit ρ height' levels :=
  fun l hm => Nat.lt_of_lt_of_le (h l hm) hle

/-- A universe formation `U_l : U_(l+1)` needs the successor level in the inventory. -/
theorem LevelsFit.formation {ρ : Nat → Nat} {height : Nat} {levels : List Level} {l : Level}
    (h : LevelsFit ρ height levels) (hl : Level.succ l ∈ levels) :
    l.eval ρ < height ∧ l.eval ρ + 1 < height :=
  ⟨Nat.lt_trans (Nat.lt_succ_self _) (h (.succ l) hl), h (.succ l) hl⟩

/-- One more than the maximum evaluated level, or zero for an empty inventory. -/
def requiredUniverseHeight (ρ : Nat → Nat) (levels : List Level) : Nat :=
  levels.foldr (fun l height => Nat.max (l.eval ρ + 1) height) 0

/-- Every finite inventory fits into a finite stack at a fixed valuation. -/
theorem levelsFit_requiredUniverseHeight (ρ : Nat → Nat) (levels : List Level) :
    LevelsFit ρ (requiredUniverseHeight ρ levels) levels := by
  induction levels with
  | nil => simp [LevelsFit]
  | cons l ls ih =>
      intro m hm
      change m.eval ρ < Nat.max (l.eval ρ + 1) (requiredUniverseHeight ρ ls)
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ih m hm) (Nat.le_max_right _ _)

example : checkUniverseBounds 0 (fun _ => 0) [] 0 [] = true := rfl
example : checkUniverseBounds 0 (fun _ => 0) [] 0 [.zero] = false := rfl

-- At height one there is room for U₀ but not for its type U₁.
example : checkUniverseBounds 0 (fun _ => 0) [] 1 [.zero, .succ .zero] = false := rfl
example : checkUniverseBounds 0 (fun _ => 0) [] 2 [.zero, .succ .zero] = true := rfl
example : checkUniverseBounds 1 (fun _ => 3) [] 3 [.max .zero (.var 0)] = false := rfl
example : checkUniverseBounds 1 (fun _ => 0) [] 2 [.var 1] = false := rfl
example : checkUniverseBounds 1 (fun _ => 0) [.eq (.var 1) .zero] 2 [] = false := rfl

-- Together these constraints require ρ(0) + 1 ≤ ρ(1) ≤ ρ(0).
example : checkUniverseBounds 2 (fun i => i + 1)
    [.le (.succ (.var 0)) (.var 1), .le (.var 1) (.var 0)] 4 [.var 0, .var 1] = false := rfl

private def exampleConstraints : List LevelConstraint :=
  [.le (.succ (.var 0)) (.var 1), .eq (.max (.var 0) (.var 1)) (.var 1)]

private def exampleLevels : List Level := [.zero, .var 0, .var 1, .succ (.var 1)]

example : checkUniverseBounds 2 (fun i => i + 1) exampleConstraints 4 exampleLevels = true := rfl
example : checkUniverseBounds 2 (fun _ => 0) exampleConstraints 4 exampleLevels = false := rfl

end RzkCore
