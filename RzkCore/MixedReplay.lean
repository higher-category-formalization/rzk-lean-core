import RzkCore.MixedGuards

/-!
# Ordered replay with mixed interval splits

Each split carries source formulas. Lowering forgets the interval terms
that produced its guards. Replay the lowered program once, then use that
derivation to check each original split, including its uniformity tests.
No command can submit a bare guard in place of the source formulas.
-/

namespace RzkCore.FullVerify.Mixed

open Modal

inductive Command where
  | declare (block : Locked.Block)
  | use (request : Locked.Use)
  | split (s : Split)
  | compare (tel : Telescope) (t r A : Tm)

def Command.lower : Command → Locked.Command
  | .declare b => .declare b
  | .use u => .use u
  | .split s => .split s.lower
  | .compare tel t r A => .compare tel t r A

def Command.dependency : Command → Option DeclarationId
  | .use u => some u.family
  | _ => none

variable {L : UniverseLimits} {p : Locked.Prefix L} {deps : List DeclarationId}

private theorem splitAt {cs : List Locked.Command} (ok : Locked.Checked p cs deps)
    (s : Locked.Split) (mem : Locked.Command.split s ∈ cs) :
    ∃ Γ, Locked.SplitAt L.height s Γ := by
  induction ok with
  | nil => cases mem
  | declare _ _ ih | use _ _ ih | compare _ _ _ _ _ _ ih =>
    exact ih (by simpa using mem)
  | split valid _ ih =>
    simp only [List.mem_cons, Locked.Command.split.injEq] at mem
    rcases mem with rfl | tail
    · exact ⟨_, valid⟩
    · exact ih tail

private theorem dependencies {cs : List Command}
    (ok : Locked.Checked p (cs.map Command.lower) deps) :
    deps = cs.filterMap Command.dependency := by
  induction cs generalizing p deps with
  | nil => cases ok; rfl
  | cons c cs ih =>
    cases c <;> simp only [List.map, Command.lower, List.filterMap_cons, Command.dependency] at *
    · cases ok with | declare _ tail => exact ih tail
    · cases ok with | use _ tail => exact congrArg (List.cons _) (ih tail)
    · cases ok with | split _ tail => exact ih tail
    · cases ok with | compare _ _ _ _ _ tail => exact ih tail

private def completeOne (h : Nat) (c : Command)
    (known : ∀ s, c = Command.split s → ∃ Γ, Locked.SplitAt h s.lower Γ) :
    Except Locked.Error (PLift (∀ s, c = Command.split s → Valid h s)) :=
  match c with
  | .split s => do
    if a : s.access then
      let v ← finish s a (known s rfl)
      return ⟨fun _ e => Command.split.inj e ▸ v.down⟩
    else throw .context
  | .declare _ | .use _ | .compare .. => .ok ⟨by simp⟩

private def complete (h : Nat) (cs : List Command)
    (known : ∀ s, Command.split s ∈ cs → ∃ Γ, Locked.SplitAt h s.lower Γ) :
    Except Locked.Error (PLift (∀ s, Command.split s ∈ cs → Valid h s)) :=
  match cs with
  | [] => .ok ⟨by simp⟩
  | c :: tail => do
    let head ← completeOne h c (fun s e => known s (List.mem_cons.mpr (.inl e.symm)))
    let rest ← complete h tail (fun s m => known s (.tail _ m))
    return ⟨fun s m => (List.mem_cons.mp m).elim
      (fun e => head.down s e.symm) (rest.down s)⟩

structure Checked (L : UniverseLimits) (ordinary : List (DeclarationSubmission Certificate))
    (cs : List Command) (ds : List CheckedDeclaration) (deps : List DeclarationId) : Prop where
  initial : FullVerify.run [] ordinary = some ds
  lowered : Locked.run L ordinary (cs.map Command.lower) = .ok (ds, deps)
  history : CheckedHistory FullVerify.Valid [] ds
  proven : ∀ d ∈ ds, ReportsValid [] ds d ∧ Proven d
  ordered : Locked.Checked (L := L) ⟨ds, []⟩ (cs.map Command.lower) deps
  uses : deps = cs.filterMap Command.dependency
  splits : ∀ s, Command.split s ∈ cs → Valid L.height s

def run (L : UniverseLimits) (ordinary : List (DeclarationSubmission Certificate))
    (cs : List Command) : Except Locked.Error (List CheckedDeclaration × List DeclarationId) :=
  match ok : Locked.run L ordinary (cs.map Command.lower) with
  | .error why => .error why
  | .ok (ds, deps) =>
    let ordered := (Locked.run_sound ok).2.2
    (complete L.height cs fun s m =>
      splitAt ordered s.lower (List.mem_map_of_mem (f := Command.lower) m)).map fun _ =>
        (ds, deps)

theorem run_sound {ordinary cs ds deps} (ok : run L ordinary cs = .ok (ds, deps)) :
    Checked L ordinary cs ds deps := by
  unfold run at ok
  split at ok
  · cases ok
  next e =>
    obtain ⟨history, proven, ordered⟩ := Locked.run_sound e
    cases h : complete L.height cs (fun s m =>
        splitAt ordered s.lower (List.mem_map_of_mem (f := Command.lower) m)) with
    | error => rw [h] at ok; cases ok
    | ok all =>
      rw [h] at ok
      cases ok
      refine ⟨?_, e, history, proven, ordered, dependencies ordered, all.down⟩
      unfold Locked.run at e
      split at e
      · cases e
      next historyOut result =>
        cases cmd : Locked.execute (L := L) ⟨historyOut, []⟩ (cs.map Command.lower) with
        | error => rw [cmd] at e; cases e
        | ok => rw [cmd] at e; cases e; exact result

end RzkCore.FullVerify.Mixed
