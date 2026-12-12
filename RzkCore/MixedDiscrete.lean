import RzkCore.MixedGuards

/-!
# Two endpoint branches of a flat interval variable

Rzk fbd8b267 and 575d5954, TypeCheck/Eval.hs (discreteAxiomOf),
Judgements.hs (checkRecOrAgainst) and Unify.hs (checkCoherence).
Both branches have the same exact type under the original lock. Their
faces partition nonempty vertex probes. This uses the flat binder
condition in Vertex, without changing entailment on arbitrary probes.
-/

namespace RzkCore.FullVerify.Mixed

open Modal Modal.Layer

/-- The first endpoint is zero for false, one for true. Both faces are
generated from the same slot. The premise is top and each branch is
restricted to precisely its own endpoint. -/
structure DiscreteSplit where
  locals : Telescope
  cubes : Cubes
  mode : Mode
  index : Nat
  kind : MixedInterval.Kind
  first : Bool
  target : Tm
  left : Tm
  right : Tm

namespace DiscreteSplit

def bit (s : DiscreteSplit) (side : Bool) := if side then !s.first else s.first

/-- False selects the left branch and true selects the right branch. -/
def arm (s : DiscreteSplit) (side : Bool) : Arm :=
  let f := endpoint s.kind s.index (s.bit side)
  ⟨f, f, if side then s.right else s.left, .snd .same⟩

structure Checked (h : Nat) (s : DiscreteSplit) (Γ : Ctx) : Prop where
  context : Locked.ContextAt h s.locals Γ
  formed : ∃ i, i < h ∧ Has (lock Γ s.mode) s.target (.univ i)
  target : Locked.Safe h (lock Γ s.mode) s.target
  left : Has (lock Γ s.mode) s.left s.target ∧ Locked.Safe h (lock Γ s.mode) s.left
  right : Has (lock Γ s.mode) s.right s.target ∧ Locked.Safe h (lock Γ s.mode) s.right

structure Valid (h : Nat) (s : DiscreteSplit) : Prop where
  slot : s.cubes[s.index]? = some (.flat, s.kind)
  checked : ∃ Γ, build s.locals = some Γ ∧ Checked h s Γ

variable {h : Nat} {s : DiscreteSplit} {V : List Row}

theorem Valid.access (ok : Valid h s) (side : Bool) :
    (s.arm side).face.access (lock (layer s.cubes) s.mode) = true := by
  simp [arm, endpoint, Formula.access, visible, Layer.read, lock, layer, ok.slot,
    guard, Mode.access, Mode.comp]
  split <;> simp [visible]

theorem Valid.typed (ok : Valid h s) (side : Bool) :
    (s.arm side).face.typed (s.cubes.map Prod.snd) :=
  Formula.scoped (ok.access side)

/-- Domain availability still holds on arbitrary probes at the lock. -/
theorem Valid.available (ok : Valid h s) (side : Bool) :
    Guard.Entails (layer s.cubes) s.mode (.both .top (s.arm side).face.guard)
      (s.arm side).domain.guard := by
  apply Guard.verify_sound (c := (s.arm side).available)
  unfold arm endpoint
  cases s.bit side <;> simp [Formula.guard, Atom.guard, test, Guard.verify, Guard.replay,
    Guard.check, Modal.Atom.visible, Point.visible, Layer.read, lock, layer, ok.slot,
    guard, Mode.access, Mode.comp]

/-- Endpoint tests are plain atoms, so the three guard views agree. -/
theorem views (s : DiscreteSplit) (side : Bool) :
    let f := (s.arm side).face
    f.guard = f.atVertex ∧ f.localHyp = f.atVertex ∧ (s.arm side).domain = f :=
  ⟨rfl, rfl, rfl⟩

theorem Valid.vertexCovered (ok : Valid h s) :
    VertexCover s.cubes .top (s.arm false).face (s.arm true).face := by
  intro V v _
  apply Bool.or_eq_true_iff.mpr
  have p := v.flat s.index s.kind ok.slot
  simp only [arm, bit, Bool.false_eq_true, ↓reduceIte]
  cases s.first
  · exact p
  · exact p.symm

theorem Valid.covered (ok : Valid h s) (v : Vertex s.cubes V) :
    ((s.arm false).face.holds V ∧ (s.arm false).domain.holds V) ∨
    ((s.arm true).face.holds V ∧ (s.arm true).domain.holds V) := by
  have pick (b : Bool) (f : (s.arm b).face.atVertex.holds V) :
      (s.arm b).face.holds V ∧ (s.arm b).domain.holds V := by
    have a := ((s.arm b).face.exact V).symm.trans f
    exact ⟨a, a⟩
  exact (Bool.or_eq_true_iff.mp (ok.vertexCovered V v rfl)).imp (pick false) (pick true)

private theorem holds_iff (side : Bool) :
    (s.arm side).face.holds V ↔ ∀ v ∈ V, v s.index = s.bit side := by
  rw [arm, endpoint, Formula.holds, List.all_eq_true]
  cases s.bit side <;> simp only [Atom.pointwise, beq_iff_eq] <;> rfl

/-- One row suffices for disjointness. Both tests hold on the empty list. -/
theorem disjoint (s : DiscreteSplit) (ne : V ≠ []) :
    ¬ ((s.arm false).face.holds V ∧ (s.arm true).face.holds V) := by
  obtain ⟨v, mem⟩ := List.exists_mem_of_ne_nil V ne
  rintro ⟨l, r⟩
  have e := ((holds_iff false).mp l v mem).symm.trans ((holds_iff true).mp r v mem)
  simp [bit] at e

theorem vertexDisjoint (s : DiscreteSplit) (ne : V ≠ []) :
    ¬ ((s.arm false).face.atVertex.holds V ∧ (s.arm true).face.atVertex.holds V) := by
  rw [← (views s false).1, ← (views s true).1, Formula.exact, Formula.exact]
  exact disjoint s ne

/-- A nonempty vertex selects a unique branch, with its actual term
checked at the shared target in the original locked context. -/
theorem Valid.select (ok : Valid h s) (v : Vertex s.cubes V) (ne : V ≠ []) :
    ∃ Γ, build s.locals = some Γ ∧ Locked.ContextAt h s.locals Γ ∧
      ∃ b, (s.arm b).face.holds V ∧ (s.arm b).domain.holds V ∧
        (∀ c, (s.arm c).face.holds V → c = b) ∧
        Has (lock Γ s.mode) (s.arm b).term s.target ∧
        Locked.Safe h (lock Γ s.mode) (s.arm b).term := by
  obtain ⟨Γ, built, checked⟩ := ok.checked
  refine ⟨Γ, built, checked.context, ?_⟩
  rcases ok.covered v with ⟨l, d⟩ | ⟨r, d⟩
  · refine ⟨false, l, d, ?_, checked.left⟩
    rintro (_ | _) f
    · rfl
    · exact False.elim (s.disjoint ne ⟨l, f⟩)
  · refine ⟨true, r, d, ?_, checked.right⟩
    rintro (_ | _) f
    · exact False.elim (s.disjoint ne ⟨f, r⟩)
    · rfl

/-- Each side has a legal singleton point, including under sharp.
Assign every coordinate the selected bit, so directed coordinates form
a constant chain and every flat slot meets its own endpoint condition. -/
theorem reachable (s : DiscreteSplit) (side : Bool) :
    ∃ v : Row, Vertex s.cubes [v] ∧ Guard.Inside s.mode [v] ∧
      Formula.top.holds [v] ∧ (s.arm side).face.holds [v] ∧ (s.arm side).domain.holds [v] := by
  let v : Row := fun _ => s.bit side
  have f : (s.arm side).face.holds [v] := (holds_iff side).mpr (by simp [v])
  refine ⟨v, ⟨?_, ?_⟩, fun _ => ⟨_, rfl⟩, rfl, f, f⟩
  · intro i j _ _
    unfold v
    cases s.bit side <;> exact .inl rfl
  · intro i k _
    unfold v
    cases s.bit side
    · exact .inl rfl
    · exact .inr rfl

def verify (h : Nat) (s : DiscreteSplit) : Except Locked.Error (PLift (Valid h s)) := do
  if slot : s.cubes[s.index]? = some (.flat, s.kind) then
    match built : build s.locals with
    | none => throw .context
    | some Γ =>
      let Δ := lock Γ s.mode
      match e : level (infer Δ s.target) with
      | none => throw (.split .formation)
      | some i =>
        if left : infer Δ s.left = some s.target then
          if right : infer Δ s.right = some s.target then
            if a : Locked.checkTelescope h s.locals = true ∧ Locked.audit h Δ s.target = true ∧
                Locked.audit h Δ s.left = true ∧ Locked.audit h Δ s.right = true then
              have target := Locked.audit_sound a.2.1
              have formed := infer_sound (level_iff.mp e)
              return ⟨slot, Γ, built, Locked.context_sound a.1 built,
                ⟨i, of_decide_eq_true (target.bound formed), formed⟩, target,
                ⟨infer_sound left, Locked.audit_sound a.2.2.1⟩,
                ⟨infer_sound right, Locked.audit_sound a.2.2.2⟩⟩
            else throw .height
          else throw (.split .right)
        else throw (.split .left)
  else throw (.split .coverage)

theorem verify_sound (ok : (verify h s).isOk) : Valid h s := by
  cases e : verify h s with
  | error => rw [e] at ok; cases ok
  | ok p => exact p.down

end DiscreteSplit
end RzkCore.FullVerify.Mixed
