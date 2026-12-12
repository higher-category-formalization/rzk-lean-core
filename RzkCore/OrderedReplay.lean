import RzkCore.MixedReplay
import RzkCore.PointReplay

/-!
# Ordinary and modal matches in one declaration prefix

The natural-number slot counts backwards through installed blocks. A
typed ordinary instance must agree with the entire signature in that
slot. Parameters, scrutinee, motive and typed method implementations
remain local inputs.
The resolved match syntax follows Rzk fbd8b2676c1aeabdad4ec3fc4df8b0948218584a.
Generated names follow the corrected 575d5954 profile of Locked.install.
-/

namespace RzkCore.FullVerify.Ordered

open PointData

variable {L : UniverseLimits}

inductive Error where
  | locked (e : Locked.Error)
  | signature | entry | locals | collision
  | pattern (e : Patterns.Error)
  deriving DecidableEq, Repr

/-- All prior blocks, including their generated names, reserve names.
Local implementations are scoped to one match. -/
def fresh (p : Locked.Prefix L) (motive : DeclarationId) (methods : List DeclarationId) :=
  let names := (motive :: methods).map DeclarationId.name
  decide names.Nodup && names.all fun n => !n.isEmpty && !p.env.names.contains n

/-- Ordinary generated entries retain the full source qualification. -/
def key (e : Elimination) : DeclarationId :=
  {e.source with name := (if e.mode = .induction then "ind-" else "rec-") ++ e.source.name}

section

variable {d : Checked L} {P : Parameters d}

structure Accepted (p : Locked.Prefix L) (slot : Nat) (w : Patterns.Prefix P)
    (e : Elimination) (s : Patterns.Match) (out : PointReplay.Report w) : Prop where
  resolved : ∃ annotations, p.data[slot]? = some (d, annotations)
  ordinary : out.ordinary = p.ordinary
  generated : out.entry = e ∧ e = d.data.eliminator w.family.mode
  motive : out.motive = w.familyName
  names : PointReplay.locals w
  available : fresh p out.motive out.methods
  selected : ∃ r : Patterns.Compiled w s, Patterns.compile w s = .ok r ∧
    out.methods = PointReplay.symbols r ∧ out.apply = r.run

def matchAt (p : Locked.Prefix L) (slot : Nat) (w : Patterns.Prefix P)
    (e : Elimination) (s : Patterns.Match) :
    Except Error {report // Accepted p slot w e s report} := do
  match found : p.data[slot]? with
  | none => throw (.locked .missing)
  | some (c, annotations) =>
    if same : c.data = d.data then
      have eq : c = d := by cases c; cases d; cases same; rfl
      if gen : e = d.data.eliminator w.family.mode then
        if names : PointReplay.locals w then
          match compiled : Patterns.compile w s with
          | .error err => throw (.pattern err)
          | .ok r =>
            if ok : fresh p w.familyName (PointReplay.symbols r) then
              return ⟨⟨p.ordinary, e, w.familyName, PointReplay.symbols r, r.run⟩,
                ⟨annotations, eq ▸ found⟩, rfl, ⟨rfl, gen⟩, rfl, names, ok,
                r, compiled, rfl, rfl⟩
            else throw .collision
        else throw .locals
      else throw .entry
    else throw .signature

variable {p : Locked.Prefix L} {w : Patterns.Prefix P} {s : Patterns.Match} {slot : Nat}
  {e : Elimination} {out : PointReplay.Report w}

theorem Accepted.shared (ok : Accepted p slot w e s out) {u : Locked.Use}
    (a : Locked.Applied p u) (atSlot : u.index = slot) :
    a.family = d ∧ u.family = s.owner := by
  obtain ⟨_, found⟩ := ok.resolved
  obtain ⟨r, _⟩ := ok.selected
  rw [← atSlot, a.resolved] at found
  have same := (Prod.mk.inj (Option.some.inj found)).1
  exact ⟨same, by rw [← a.named, same, r.subject.1]⟩

theorem Accepted.reserved (ok : Accepted p slot w e s out) :
    (key out.entry).name ∈ p.env.names := by
  obtain ⟨annotations, found⟩ := ok.resolved
  rw [ok.generated.1, ok.generated.2]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨d, List.mem_map.mpr ⟨(d, annotations), List.mem_of_getElem? found, rfl⟩, ?_⟩
  cases w.family.mode <;> by_cases recurs : d.data.recursive <;>
    by_cases single : d.data.points.length = 1 <;>
    simp [key, Signature.eliminator, Signature.names, generatedNames, recurs, single]

theorem Accepted.exact (ok : Accepted p slot w e s out) (id : DeclarationId) :
    id ∈ out.methods ↔ ∃ a ∈ s.arms, Patterns.headId a.body = some id := by
  obtain ⟨r, _, eq, _⟩ := ok.selected
  rw [eq, PointReplay.symbols_iff]

theorem Accepted.compute (ok : Accepted p slot w e s out) (k : Tag d) :
    ∃ (id : DeclarationId) (method : Patterns.Method P w.family.motive k),
      out.methods[k.val]? = some id ∧ w.prior id = some ⟨k, method⟩ ∧
      ∀ (x : Args P k) (ts : PointData.Children P k x),
        out.apply _ (.node k x ts) =
          method x (fun i => ⟨ts i, out.apply _ (ts i)⟩) := by
  obtain ⟨r, _, names, eq⟩ := ok.selected
  refine ⟨_, _, ?_, (r.methods k).lookup, ?_⟩
  · simp [names, PointReplay.symbols, k.isLt]
  · rw [eq]
    exact r.compute k

end

inductive Command (L : UniverseLimits) where
  | declare (b : Locked.Block)
  | use (u : Locked.Use)
  | «match» {d : Checked L} {P : Parameters d} (slot : Nat) (w : Patterns.Prefix P)
      (entry : Elimination) (s : Patterns.Match)
  | split (s : Mixed.Split)
  | compare (tel : Modal.Telescope) (t r A : Modal.Tm)

def Command.erase : Command L → Option Mixed.Command
  | .declare b => some (.declare b)
  | .use u => some (.use u)
  | .match .. => none
  | .split s => some (.split s)
  | .compare tel t r A => some (.compare tel t r A)

/-- The result of each ordinary match stays indexed by its own motive.
No dynamic cast is needed to evaluate its dependent function. -/
def Reports : List (Command L) → Type
  | [] => Unit
  | .match _ w _ _ :: cs => PointReplay.Report w × Reports cs
  | _ :: cs => Reports cs

inductive Lookup where
  | modal (slot : Nat) (family : DeclarationId) (mode : Modal.Mode)
  | point (slot : Nat) (entry : Elimination) (motive : DeclarationId)
      (methods : List DeclarationId)
  deriving DecidableEq

def lookups : (cs : List (Command L)) → Reports cs → List Lookup
  | [], _ => []
  | .match i _ _ _ :: cs, rs => .point i rs.1.entry rs.1.motive rs.1.methods :: lookups cs rs.2
  | .use u :: cs, rs => .modal u.index u.family u.mode :: lookups cs rs
  | .declare _ :: cs, rs | .split _ :: cs, rs | .compare .. :: cs, rs => lookups cs rs

def Lookup.modalFamily : Lookup → Option DeclarationId
  | .modal _ family _ => some family
  | .point .. => none

inductive OrderedAt : Locked.Prefix L → (cs : List (Command L)) → Reports cs → Prop where
  | nil {p} : OrderedAt p [] ()
  | declare {p q b cs rs} : Locked.install p b = some q → OrderedAt q cs rs →
      OrderedAt p (.declare b :: cs) rs
  | use {p u cs rs} : Locked.Applied p u → OrderedAt p cs rs →
      OrderedAt p (.use u :: cs) rs
  | «match» {p i d} {P : Parameters d} {w : Patterns.Prefix P} {e s r cs rs} :
      Accepted p i w e s r → OrderedAt p cs rs → OrderedAt p (.match i w e s :: cs) (r, rs)
  | split {p s cs rs} : Mixed.Valid L.height s → OrderedAt p cs rs →
      OrderedAt p (.split s :: cs) rs
  | compare {p tel t r A cs rs} : Locked.compareAt L.height tel t r A →
      OrderedAt p cs rs → OrderedAt p (.compare tel t r A :: cs) rs

variable {p : Locked.Prefix L} {cs : List (Command L)} {rs : Reports cs}

/-- Removing ordinary matches leaves exactly the modal family lookups
of the remaining commands, including repeated uses. -/
theorem modalDependencies (cs : List (Command L)) (rs : Reports cs) :
    (lookups cs rs).filterMap Lookup.modalFamily =
      (cs.filterMap Command.erase).filterMap Mixed.Command.dependency := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | «match» => exact ih rs.2
    | use u => exact congrArg (List.cons u.family) (ih rs)
    | declare | split | compare => exact ih rs

/-- Erase ordinary uses. Every modal lookup still has its original
position in the installed prefix, including after earlier uses. -/
theorem OrderedAt.project (ok : OrderedAt p cs rs) :
    Locked.Checked p ((cs.filterMap Command.erase).map Mixed.Command.lower)
      ((lookups cs rs).filterMap Lookup.modalFamily) := by
  induction ok with
  | nil => exact .nil
  | declare h _ ih => exact .declare h ih
  | use h _ ih => exact .use h ih
  | «match» _ _ ih => exact ih
  | split h _ ih =>
    obtain ⟨_, valid⟩ := h.checked
    exact .split valid ih
  | compare h _ ih =>
    obtain ⟨_, context, cmp, left, right, bound⟩ := Locked.compare_sound h
    exact .compare context cmp left right bound ih

theorem OrderedAt.splits (ok : OrderedAt p cs rs) (a : Mixed.Split)
    (mem : Command.split a ∈ cs) : Mixed.Valid L.height a := by
  induction ok with
  | nil => cases mem
  | declare _ _ ih | use _ _ ih | «match» _ _ ih | compare _ _ ih =>
    exact ih (by simpa using mem)
  | split h _ ih =>
    simp only [List.mem_cons, Command.split.injEq] at mem
    rcases mem with rfl | tail
    · exact h
    · exact ih tail

def execute (p : Locked.Prefix L) : (cs : List (Command L)) →
    Except Error {rs // OrderedAt p cs rs}
  | [] => .ok ⟨(), .nil⟩
  | .declare b :: cs => do
    match ok : Locked.install p b with
    | none => throw (.locked .invalidBlock)
    | some q =>
      let tail ← execute q cs
      return ⟨tail.val, .declare ok tail.property⟩
  | .use u :: cs => do
    let a ← (Locked.applyAt p u).mapError Error.locked
    let tail ← execute p cs
    return ⟨tail.val, .use a tail.property⟩
  | .match i w e s :: cs => do
    let a ← matchAt p i w e s
    let tail ← execute p cs
    return ⟨(a.val, tail.val), .match a.property tail.property⟩
  | .split s :: cs => do
    let a ← (Mixed.verify L.height s).mapError Error.locked
    let tail ← execute p cs
    return ⟨tail.val, .split a.down tail.property⟩
  | .compare tel t r A :: cs => do
    if ok : Locked.compareAt L.height tel t r A then
      let tail ← execute p cs
      return ⟨tail.val, .compare ok tail.property⟩
    else throw (.locked .comparison)

structure Sound (inputs : PointReplay.History) (cs : List (Command L))
    (ds : List CheckedDeclaration) (rs : Reports cs) : Prop where
  initial : FullVerify.run [] inputs = some ds
  history : CheckedHistory FullVerify.Valid [] ds
  proven : ∀ d ∈ ds, ReportsValid [] ds d ∧ Proven d
  ordered : OrderedAt ⟨ds, []⟩ cs rs

def run (inputs : PointReplay.History) (cs : List (Command L)) :
    Except Error (List CheckedDeclaration × Reports cs) :=
  match FullVerify.run [] inputs with
  | none => .error (.locked .ordinary)
  | some ds => (execute ⟨ds, []⟩ cs).map (fun r => (ds, r.val))

theorem run_sound {inputs ds} (ok : run inputs cs = .ok (ds, rs)) : Sound inputs cs ds rs := by
  unfold run at ok
  cases e : FullVerify.run [] inputs with
  | none => rw [e] at ok; cases ok
  | some history =>
    simp only [e] at ok
    cases f : execute ⟨history, []⟩ cs with
    | error => rw [f] at ok; cases ok
    | ok result =>
      rw [f] at ok
      cases ok
      have valid := FullVerify.run_sound e
      exact ⟨e, valid.1, fun d hd => ⟨valid.2 d hd, closed_sound e d hd⟩, result.property⟩

end RzkCore.FullVerify.Ordered
