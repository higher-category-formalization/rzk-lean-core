import RzkCore.OrderedPaths

/-!
# Several paths over the same point declaration

In Rzk fbd8b267 and 575d5954 (TypeCheck/Decl/Data.hs, methodsPis
and computeTy), one pair of ordinary eliminators serves the entire
declaration. Each path contributes a pair of propositional computations.
Here all points precede all paths. As in OrderedPaths, a local use
checks an explicit witness, without adding a computation to conversion.
-/

namespace RzkCore.FullVerify.Paths

open PathData

structure Family where
  first : Block
  rest : List Block

namespace Family

def blocks (b : Family) := b.first :: b.rest

def signatures (b : Family) : Prefix := b.blocks.map Block.signature

private def pathNames (s : Signature) :=
  [s.path, computeName s .induction, computeName s .recursion]

/-- Only the first block contributes the shared names. Keep every path
and computation name so that a duplicate fails the uniqueness check. -/
def names (b : Family) :=
  b.first.signature.names ++ b.rest.flatMap fun c => pathNames c.signature

variable {L : UniverseLimits} {p : Locked.Prefix L} {prior next : Prefix} {b : Family}

def install (p : Locked.Prefix L) (prior : Prefix) (b : Family) : Option Prefix :=
  if b.names.Nodup ∧ separate prior b.names ∧
      b.blocks.all (fun c =>
        decide (c.signature.data = b.first.signature.data ∧
          c.signature.maps = b.first.signature.maps ∧ c.signature.params = b.first.signature.params) &&
        PathData.verify p.env c.signature c.ascriptions) then
    some (b.signatures ++ prior)
  else none

structure Installed (p : Locked.Prefix L) (prior : Prefix) (b : Family) (next : Prefix) : Prop where
  order : next = b.signatures ++ prior
  unique : b.names.Nodup
  distinct : separate prior b.names
  shared : ∀ c ∈ b.blocks, c.signature.data = b.first.signature.data ∧
    c.signature.maps = b.first.signature.maps ∧ c.signature.params = b.first.signature.params
  verified : ∀ c ∈ b.blocks, Checked p.env c.signature ∧
    (c.ascriptions.map Request.key).Nodup ∧ ∀ r ∈ c.ascriptions, r.Typed c.signature

theorem installed (ok : install p prior b = some next) : Installed p prior b next := by
  unfold install at ok
  split at ok
  · rename_i h
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨(Option.some.inj ok).symm, h.1, h.2.1, fun c hc => (h.2.2 c hc).1,
      fun c hc => verify_sound (h.2.2 c hc).2⟩
  · contradiction

private theorem mem_names {s : Signature} {n : String} :
    n ∈ s.names ↔ n ∈ pathNames s ∨
      n ∈ [s.data.source.name, "ind-" ++ s.data.source.name, "rec-" ++ s.data.source.name] ++
        s.data.points.map PointData.Point.name := by
  simp [Signature.names, pathNames, computeName, or_assoc, or_comm, or_left_comm]

/-- The flattened lookup prefix repeats shared names. Its membership
test agrees exactly with the reservations made at installation. -/
theorem Installed.reserved (h : Installed p prior b next) {n : String} :
    n ∈ Paths.names next ↔ n ∈ b.names ∨ n ∈ Paths.names prior := by
  rw [h.order]
  simp only [Paths.names, signatures, blocks, List.flatMap_append, List.mem_append,
    List.flatMap_map, List.flatMap_cons, names, List.mem_flatMap]
  apply or_congr_left
  constructor
  · rintro (hn | ⟨c, hc, hn⟩)
    · exact .inl hn
    rcases mem_names.mp hn with path | shared
    · exact .inr ⟨c, hc, path⟩
    rw [(h.shared c (.tail _ hc)).1] at shared
    exact .inl (mem_names.mpr (.inr shared))
  · rintro (hn | ⟨c, hc, hn⟩)
    · exact .inl hn
    exact .inr ⟨c, hc, mem_names.mpr (.inl hn)⟩

/-- All computations in one specialization use the same interpretation
of the shared heads. Field values, path heads and path branches remain
local to the individual constructor. -/
structure Interpretation where
  ctx : Context
  mode : PointData.Mode
  carrier : Expr
  motive : Expr
  sectionTerm : Expr
  maps : List Expr
  points : List Expr
  methods : List Expr
  deriving DecidableEq

def interpretation (u : Use) : Interpretation :=
  ⟨u.ctx, u.step.mode, u.step.carrier, u.step.motive, u.step.sectionTerm,
    u.step.maps, u.step.points, u.step.methods⟩

/-- Immediately after installing the family, check one local computation
per path in declaration order. This does not install the witnesses. -/
def applyAll (p : Locked.Prefix L) (prior : Prefix) (b : Family) (us : List Use) : Option Prefix :=
  match install p prior b, us with
  | some next, u :: vs =>
    if (u :: vs).map Use.index = List.range b.signatures.length ∧
        (u :: vs).all (fun v => decide (interpretation v = interpretation u) &&
          (applyAt L next v).toOption.isSome) then
      some next
    else none
  | _, _ => none

structure AppliedAll (p : Locked.Prefix L) (prior : Prefix) (b : Family)
    (us : List Use) (next : Prefix) : Prop where
  family : Installed p prior b next
  slots : us.map Use.index = List.range b.signatures.length
  shared : ∃ i, ∀ u ∈ us, interpretation u = i
  applied : ∀ u ∈ us, Applied L next u

variable {us : List Use}

theorem applyAll_sound (ok : applyAll p prior b us = some next) :
    AppliedAll p prior b us next := by
  unfold applyAll at ok
  split at ok
  · rename_i result u vs ins
    split at ok
    · rename_i h
      cases ok
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Option.isSome_iff_exists] at h
      refine ⟨installed ins, h.1, ⟨interpretation u, fun v hv => (h.2 v hv).1⟩, ?_⟩
      intro v hv
      obtain ⟨a, _⟩ := (h.2 v hv).2
      exact a.down
    · contradiction
  · contradiction

/-- Every declared path has its own checked witness at its original
position. In particular, no witness for a sibling or earlier declaration
can fill a missing slot. -/
theorem AppliedAll.witness (h : AppliedAll p prior b us next) {i : Nat} {s : Signature}
    (atSlot : b.signatures[i]? = some s) :
    ∃ u, us[i]? = some u ∧ u.index = i ∧ u.step.signature = s ∧
      EquationTyped (generic s) u.step.mode u.step.proposed ∧
      Derivable L (.isType u.ctx u.target .zero) ∧ Derivable L (.hasType u.ctx u.term u.target) := by
  have bound := (List.getElem?_eq_some_iff.mp atSlot).choose
  have slot : (us.map Use.index)[i]? = some i := by rw [h.slots, List.getElem?_range bound]
  rw [List.getElem?_map, Option.map_eq_some_iff] at slot
  obtain ⟨u, hu, hi⟩ := slot
  have a := h.applied u (List.mem_of_getElem? hu)
  have found := a.resolved
  rw [hi, h.family.order, List.getElem?_append_left bound, atSlot] at found
  have same := (Option.some.inj found).symm
  refine ⟨u, hu, hi, same, ?_, a.derivable⟩
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp (List.mem_of_getElem? atSlot)
  rw [a.exactEquation, same, ← eq]
  exact equation_typed (h.family.verified c hc).1 _ _

end Family
end RzkCore.FullVerify.Paths
