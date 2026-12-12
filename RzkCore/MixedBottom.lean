import RzkCore.MixedGuards

/-!
# Locked recBOT for mixed restrictions

Rzk fbd8b267 and 575d5954, TypeCheck/Judgements.hs (RecBottom),
Context.hs (applyModality) and Eval.hs (simplifyLHSwithDisjunctions,
saturateBottom). We check a sufficient structural contradiction against
a supplied target. This is a separate elimination judgment. No new term
inhabits the unguarded Modal.Has judgment.
-/

namespace RzkCore.FullVerify.Mixed

open Modal Modal.Layer

/-- The cube and term telescopes precede the lock. The outer restriction
also precedes it. The premise is introduced *after* it. -/
structure Bottom where
  locals : Telescope
  cubes : Cubes
  mode : Mode
  outer : Formula
  premise : Formula
  target : Tm

namespace Bottom

/-- Plain contradictions persist across every lock. An explicit sharp
tope can contribute only after a sharp accumulated lock on that tope.
Both alternatives of a disjunction must close independently. -/
inductive Refutes (m : Mode) : Formula → Prop where
  | bot : Refutes m .bot
  | zeroOne {k} : Refutes m (.atom ⟨.eq, k, .bot k, .top k⟩)
  | oneZero {k} : Refutes m (.atom ⟨.eq, k, .top k, .bot k⟩)
  | left {p q} : Refutes m p → Refutes m (.both p q)
  | right {p q} : Refutes m q → Refutes m (.both p q)
  | either {p q} : Refutes m p → Refutes m q → Refutes m (.either p q)
  | sharp {p} : m = .sharp → Refutes m p → Refutes m (.sharp p)

def refute (m : Mode) : (p : Formula) → Option (PLift (Refutes m p))
  | .top => none
  | .bot => some ⟨.bot⟩
  | .atom ⟨.le, _⟩ => none
  | .atom ⟨.eq, a⟩ =>
    let k := a.kind
    if e : a = ⟨k, .bot k, .top k⟩ then some ⟨e.symm ▸ Refutes.zeroOne⟩
    else if e : a = ⟨k, .top k, .bot k⟩ then some ⟨e.symm ▸ Refutes.oneZero⟩
    else none
  | .both p q =>
    match refute m p with
    | some a => some ⟨.left a.down⟩
    | none => (refute m q).map fun b => ⟨.right b.down⟩
  | .either p q => do
    let a ← refute m p
    let b ← refute m q
    return ⟨.either a.down b.down⟩
  | .sharp p =>
    if e : m = .sharp then (refute m p).map fun a => ⟨.sharp e a.down⟩
    else none

variable {α : Type u} {m : Mode} {p : Formula} {h : Nat} {s : Bottom}

/-- A necessary pointwise condition on the available hypotheses.
Hidden sharp premises supply no information. This is not an
interpretation of modalities or of the term layer. -/
def atPoint (M : MixedInterval.Model α) (ρ : Nat → α) (m : Mode) : Formula → Prop
  | .top => True
  | .bot => False
  | .atom ⟨.le, a⟩ => a.Le M ρ
  | .atom ⟨.eq, a⟩ => a.lhs.eval M ρ = a.rhs.eval M ρ
  | .both p q => atPoint M ρ m p ∧ atPoint M ρ m q
  | .either p q => atPoint M ρ m p ∨ atPoint M ρ m q
  | .sharp p => m = .sharp → atPoint M ρ m p

theorem Refutes.point (r : Refutes m p) (M : MixedInterval.Model α) (ρ : Nat → α) :
    ¬ atPoint M ρ m p := by
  induction r with
  | bot => exact id
  | zeroOne => exact M.distinct
  | oneZero => exact Ne.symm M.distinct
  | left _ ih => exact fun e => ih e.1
  | right _ ih => exact fun e => ih e.2
  | either _ _ l r => exact fun e => e.elim l r
  | sharp lock _ ih => exact fun e => ih (e lock)

/-- The nonempty probe hypothesis matters. Even the mixed comparison
zero = one holds vacuously on the empty list of Boolean rows. -/
theorem Refutes.probe (r : Refutes m p) {V : List Row} (ne : V ≠ []) :
    ¬ p.holds V := by
  induction r generalizing V with
  | bot => exact Bool.false_ne_true
  | zeroOne | oneZero =>
    cases V with
    | nil => contradiction
    | cons => exact Bool.false_ne_true
  | left _ ih => exact fun e => ih ne (Bool.and_eq_true_iff.mp e).1
  | right _ ih => exact fun e => ih ne (Bool.and_eq_true_iff.mp e).2
  | either _ _ l r => exact fun e => (Bool.or_eq_true_iff.mp e).elim (l ne) (r ne)
  | sharp _ _ ih =>
    cases V with
    | nil => contradiction
    | cons v vs =>
      intro e
      exact ih (V := [v]) (by simp) (Bool.and_eq_true_iff.mp e).1

structure Valid (h : Nat) (s : Bottom) : Prop where
  outerAccess : s.outer.access (layer s.cubes)
  localAccess : s.premise.access (lock (layer s.cubes) s.mode)
  formed : ∃ Γ i, build s.locals = some Γ ∧ Locked.ContextAt h s.locals Γ ∧
    Has (lock Γ s.mode) s.target (.univ i) ∧ i < h ∧ Locked.Safe h (lock Γ s.mode) s.target
  impossible : Refutes s.mode s.outer ∨ Refutes .id s.premise

theorem Valid.scoped (ok : Valid h s) :
    s.outer.typed (s.cubes.map Prod.snd) ∧ s.premise.typed (s.cubes.map Prod.snd) :=
  ⟨Formula.scoped (m := .id) (by rw [lock_id]; exact ok.outerAccess),
    Formula.scoped ok.localAccess⟩

theorem Valid.point (ok : Valid h s) (M : MixedInterval.Model α) (ρ : Nat → α) :
    atPoint M ρ s.mode s.outer → atPoint M ρ .id s.premise → False := by
  intro a b
  exact ok.impossible.elim (fun r => r.point M ρ a) (fun r => r.point M ρ b)

theorem Valid.probe (ok : Valid h s) {V : List Row} (ne : V ≠ []) :
    s.outer.holds V → s.premise.holds V → False := by
  intro a b
  exact ok.impossible.elim (fun r => r.probe ne a) (fun r => r.probe ne b)

def verify (h : Nat) (s : Bottom) : Except Locked.Error (PLift (Valid h s)) := do
  match built : build s.locals with
  | none => throw .context
  | some Γ =>
    if scope : s.outer.access (layer s.cubes) = true ∧
        s.premise.access (lock (layer s.cubes) s.mode) = true then
      match eq : level (infer (lock Γ s.mode) s.target) with
      | none => throw (.split .formation)
      | some i =>
        if bound : Locked.checkTelescope h s.locals = true ∧
            Locked.audit h (lock Γ s.mode) s.target = true then
          have d := infer_sound (level_iff.mp eq)
          have safe := Locked.audit_sound bound.2
          have finish (r : Refutes s.mode s.outer ∨ Refutes .id s.premise) : Valid h s :=
            ⟨scope.1, scope.2, ⟨Γ, i, built, Locked.context_sound bound.1 built, d,
              of_decide_eq_true (safe.bound d), safe⟩, r⟩
          match refute s.mode s.outer with
          | some a => return ⟨finish (.inl a.down)⟩
          | none =>
            let some b := refute .id s.premise | throw (.split .coverage)
            return ⟨finish (.inr b.down)⟩
        else throw .height
    else throw .context

theorem verify_sound (ok : (verify h s).isOk) : Valid h s := by
  cases e : verify h s with
  | error => rw [e] at ok; cases ok
  | ok p => exact p.down

end Bottom
end RzkCore.FullVerify.Mixed
