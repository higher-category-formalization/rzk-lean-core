import RzkCore.FullVerify

/-!
# Local replay of a resolved ordinary point match

The local environment supplies an intrinsic instance of a first-order
point signature, a small motive and typed method implementations. Check
the signature and generated eliminator against the closed ordinary
history. Then check the written match and report exactly the method
symbols selected in constructor order, independent of source arm order.
These specialized inputs do not become axioms in that history.
-/

namespace RzkCore.FullVerify.PointReplay

open PointData Patterns

variable {L : UniverseLimits} {d : Checked L} {P : Parameters d}
  {w : Patterns.Prefix P} {s : Match}

abbrev History := List (DeclarationSubmission Certificate)

def symbols (r : Compiled w s) : List DeclarationId :=
  List.ofFn fun k : Tag d => (r.methods k).symbol

theorem symbols_iff (r : Compiled w s) (id : DeclarationId) :
    id ∈ symbols r ↔ ∃ a ∈ s.arms, headId a.body = some id := by
  rw [symbols, List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, (r.methods k).present, (r.methods k).symbol_eq⟩
  · rintro ⟨a, ha, eq⟩
    obtain ⟨k, rfl⟩ := r.coverage a ha
    exact ⟨k, Option.some.inj ((r.methods k).symbol_eq.symm.trans eq)⟩

/-- The generated eliminator and its motive precede the named methods.
The ordinary history carries its own transitive dependency reports. -/
structure Report (w : Patterns.Prefix P) where
  ordinary : List CheckedDeclaration
  entry : Elimination
  motive : DeclarationId
  methods : List DeclarationId
  apply : ∀ i (t : Tree P i), w.family.motive i t

def fresh (ds : List CheckedDeclaration) (r : Compiled w s) : Bool :=
  let names := (w.familyName :: symbols r).map DeclarationId.name
  let reserved := (Environment.mk (L := L) ds [d]).names
  decide names.Nodup && names.all fun n => !n.isEmpty && !reserved.contains n

def locals (w : Patterns.Prefix P) : Bool :=
  w.subject != "" && w.subject != "_" &&
    (!d.data.indexed || (w.indexName != "" && w.indexName != "_"))

structure Accepted (inputs : History) (w : Patterns.Prefix P) (s : Match)
    (out : Report w) : Prop where
  initial : FullVerify.run [] inputs = some out.ordinary
  history : CheckedHistory FullVerify.Valid [] out.ordinary
  proven : ∀ j ∈ out.ordinary, ReportsValid [] out.ordinary j ∧ Proven j
  installed : (Environment.mk (L := L) out.ordinary []).install d.data
    [.eliminate w.family.mode out.entry] = some ⟨out.ordinary, [d]⟩
  generated : out.entry = d.data.eliminator w.family.mode
  motive : out.motive = w.familyName
  names : locals w
  selected : ∃ r : Compiled w s, Patterns.compile w s = .ok r ∧
    fresh out.ordinary r ∧ out.methods = symbols r ∧ out.apply = r.run

private theorem exactInstall {ds : List CheckedDeclaration} {m : Mode} {e : Elimination}
    {env : Environment L}
    (ok : (Environment.mk (L := L) ds []).install d.data [.eliminate m e] = some env) :
    env = ⟨ds, [d]⟩ ∧ e = d.data.eliminator m := by
  unfold Environment.install at ok
  cases chk : PointData.check L d.data [.eliminate m e] with
  | none => simp [chk] at ok
  | some c =>
    obtain ⟨dataEq, _, entries⟩ := check_exact chk
    obtain ⟨_, eq⟩ := entries _ (List.mem_singleton_self _)
    cases eq
    have same : c = d := by cases c; cases d; cases dataEq; rfl
    subst c
    simp [chk, guard] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact ⟨rfl, rfl⟩

def run (inputs : History) (w : Patterns.Prefix P) (entry : Elimination)
    (s : Match) : Option (Report w) := do
  let ds ← FullVerify.run [] inputs
  let _ ← (Environment.mk (L := L) ds []).install d.data [.eliminate w.family.mode entry]
  guard (locals w)
  let r ← (Patterns.compile w s).toOption
  guard (fresh ds r)
  return ⟨ds, entry, w.familyName, symbols r, r.run⟩

theorem run_sound {inputs entry out}
    (ok : run inputs w entry s = some out) :
    Accepted inputs w s out ∧ out.entry = entry := by
  unfold run at ok
  cases hist : FullVerify.run [] inputs with
  | none => simp [hist] at ok
  | some ds =>
    cases inst : (Environment.mk (L := L) ds []).install d.data
        [.eliminate w.family.mode entry] with
    | none => simp [hist, inst] at ok
    | some env =>
      obtain ⟨rfl, gen⟩ := exactInstall (d := d) inst
      cases compiled : Patterns.compile w s with
      | error => simp [hist, compiled, Except.toOption] at ok
      | ok r =>
        simp [hist, inst, compiled, Except.toOption, guard] at ok
        split at ok <;> try contradiction
        split at ok <;> try contradiction
        next validLocals freshNames =>
          cases ok
          exact ⟨⟨hist, (FullVerify.run_sound hist).1, fun j mem =>
            ⟨(FullVerify.run_sound hist).2 j mem, closed_sound hist j mem⟩,
            inst, gen, rfl, validLocals, r, compiled, freshNames, rfl, rfl⟩, rfl⟩

variable {inputs : History} {out : Report w}

def Report.value (out : Report w) : w.family.motive w.index w.value :=
  out.apply w.index w.value

theorem Accepted.exact (ok : Accepted inputs w s out) (id : DeclarationId) :
    id ∈ out.methods ↔ ∃ a ∈ s.arms, headId a.body = some id := by
  obtain ⟨r, _, _, eq, _⟩ := ok.selected
  rw [eq, symbols_iff]

/-- Computation uses the implementation found at the reported symbol,
with each recursive hypothesis on its own child. -/
theorem Accepted.compute (ok : Accepted inputs w s out) (k : Tag d) :
    ∃ (id : DeclarationId) (method : Patterns.Method P w.family.motive k),
      out.methods[k.val]? = some id ∧ w.prior id = some ⟨k, method⟩ ∧
      ∀ (x : Args P k) (ts : PointData.Children P k x),
        out.apply _ (.node k x ts) =
          method x (fun i => ⟨ts i, out.apply _ (ts i)⟩) := by
  obtain ⟨r, _, _, names, eq⟩ := ok.selected
  refine ⟨_, _, ?_, (r.methods k).lookup, ?_⟩
  · simp [names, symbols, k.isLt]
  · rw [eq]
    exact r.compute k

theorem Accepted.permute {s' : Match} {out' : Report w}
    (a : Accepted inputs w s out) (b : Accepted inputs w s' out')
    (h : s.arms.Perm s'.arms) : out.methods = out'.methods ∧ out.apply = out'.apply := by
  obtain ⟨r, _, _, names, eq⟩ := a.selected
  obtain ⟨r', _, _, names', eq'⟩ := b.selected
  obtain ⟨arms, methods⟩ := r.permute r' h
  rw [names, names', eq, eq']
  refine ⟨congrArg List.ofFn (funext fun k => ?_), methods⟩
  have id := (r.methods k).symbol_eq
  rw [arms, (r'.methods k).symbol_eq] at id
  exact (Option.some.inj id).symm

end RzkCore.FullVerify.PointReplay
