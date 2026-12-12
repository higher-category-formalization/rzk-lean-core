import RzkCore.ModalElimination
import RzkCore.FullVerify

/-!
# Checking finite heights through modal elimination

This layer of #705 takes the explicit natural number levels of Modal.Tm.
An occurrence is checked in the precise context used for synthesis, even
under a lock, in a discarded argument, or in the motive of a modal let.
The height is shared with the generated declaration prefix. Local terms
and face equations are hypotheses of the resulting judgment.
-/

namespace RzkCore.FullVerify.Locked

open Modal Modal.Layer

/-- Every explicit universe inside a synthesized type must be available.
For the subject itself, the occurrence check below also sees its successor. -/
def fits (h : Nat) : Tm → Bool
  | .univ i => decide (i < h)
  | .var _ | .unitType | .unit => true
  | .identity A a x => fits h A && fits h a && fits h x
  | .refl A a => fits h A && fits h a
  | .idJ A a C d x p => fits h A && fits h a && fits h C && fits h d && fits h x && fits h p
  | .box _ A | .intro _ A | .fst A | .snd A => fits h A
  | .pi _ A B | .sigma _ A B | .lam _ A B | .app _ A B => fits h A && fits h B
  | .pair _ A B a b | .letM _ _ A B a b => fits h A && fits h B && fits h a && fits h b

/-- Include each subject together with the lock and extension under
which it is actually checked. -/
def occurrences (Γ : Ctx) (t : Tm) : List (Ctx × Tm) :=
  (Γ, t) :: match t with
  | .var _ | .univ _ | .unitType | .unit => []
  | .identity A a x => occurrences Γ A ++ occurrences Γ a ++ occurrences Γ x
  | .refl A a => occurrences Γ A ++ occurrences Γ a
  | .idJ A a C d x p =>
      occurrences Γ A ++ occurrences Γ a ++
      occurrences (extend (extend Γ .id A) .id (Tm.pathBinder A a)) C ++
      occurrences Γ d ++ occurrences Γ x ++ occurrences Γ p
  | .box m A | .intro m A => occurrences (lock Γ m) A
  | .pi m A B | .sigma m A B | .lam m A B =>
      occurrences (lock Γ m) A ++ occurrences (extend Γ m A) B
  | .app m f a => occurrences Γ f ++ occurrences (lock Γ m) a
  | .pair m A B a b => occurrences (lock Γ m) A ++ occurrences (extend Γ m A) B ++
      occurrences (lock Γ m) a ++ occurrences Γ b
  | .fst p | .snd p => occurrences Γ p
  | .letM e m A B v b =>
      occurrences (lock Γ (e.comp m)) A ++ occurrences (extend Γ e (.box m A)) B ++
      occurrences (lock Γ e) v ++ occurrences (extend Γ (e.comp m) A) b

/-- A bare universe is itself the classifier. For every other result,
also synthesize the classifier of the type in this precise context. -/
def classifier (Γ : Ctx) : Tm → Option Nat
  | .univ i => some i
  | A => level (infer Γ A)

def available (h : Nat) (Γ : Ctx) (A : Tm) :=
  fits h A && (classifier Γ A).any (fun i => decide (i < h))

def audit (h : Nat) (Γ : Ctx) (t : Tm) :=
  decide (0 < h) && (occurrences Γ t).all fun (Δ, u) => (infer Δ u).any (available h Δ)

structure Safe (h : Nat) (Γ : Ctx) (t : Tm) : Prop where
  small : 0 < h
  all : ∀ Δ u, (Δ, u) ∈ occurrences Γ t → ∃ B, Has Δ u B ∧ available h Δ B = true

theorem audit_sound {h Γ t} (ok : audit h Γ t) : Safe h Γ t := by
  simp only [audit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1, fun Δ u m => ?_⟩
  have p : (infer Δ u).any (available h Δ) = true := ok.2 (Δ,u) m
  cases e : infer Δ u with
  | none => rw [e] at p; cases p
  | some B => exact ⟨B, infer_sound e, by rw [e] at p; exact p⟩

theorem Safe.availableType {h Γ t A} (s : Safe h Γ t) (typed : Has Γ t A) : available h Γ A = true := by
  obtain ⟨_, p, fit⟩ := s.all Γ t (by rw [occurrences.eq_def]; exact .head _)
  exact Option.some.inj (p.synthesized.symm.trans typed.synthesized) ▸ fit

theorem Safe.bound {h Γ t A} (s : Safe h Γ t) (typed : Has Γ t A) : fits h A = true :=
  (Bool.and_eq_true_iff.mp (s.availableType typed)).1

theorem Safe.formation {h Γ t A} (s : Safe h Γ t) (typed : Has Γ t A)
    (compound : ∀ i, A ≠ .univ i) : ∃ i, i < h ∧ Has Γ A (.univ i) := by
  have ok := (Bool.and_eq_true_iff.mp (s.availableType typed)).2
  have e : classifier Γ A = level (infer Γ A) := by
    cases A <;> first | rfl | exact False.elim (compound _ rfl)
  rw [e] at ok
  cases l : level (infer Γ A) with
  | none => rw [l] at ok; cases ok
  | some i =>
    rw [l] at ok
    exact ⟨i, of_decide_eq_true ok, infer_sound (level_iff.mp l)⟩

inductive ContextAt (h : Nat) : Telescope → Ctx → Prop where
  | nil : ContextAt h [] empty
  | cons {tel Γ m A i} : ContextAt h tel Γ → Safe h (lock Γ m) A →
      Has (lock Γ m) A (.univ i) → i < h →
      ContextAt h ((m,A) :: tel) (extend Γ m A)

def checkTelescope (h : Nat) : Telescope → Bool
  | [] => true
  | (m,A) :: tel => checkTelescope h tel && (build tel).any fun Γ => audit h (lock Γ m) A

theorem context_sound {h tel Γ} (ok : checkTelescope h tel) (built : build tel = some Γ) :
    ContextAt h tel Γ := by
  induction tel generalizing Γ with
  | nil => cases built; exact .nil
  | cons head tail ih =>
    obtain ⟨m,A⟩ := head
    simp only [build, Option.bind_eq_some_iff, Option.map_eq_some_iff, level_iff] at built
    obtain ⟨Δ, e, i, hi, rfl⟩ := built
    simp only [checkTelescope, e, Bool.and_eq_true, Option.any] at ok
    have s := audit_sound ok.2
    have d := infer_sound hi
    exact .cons (ih ok.1 e) s d (of_decide_eq_true (s.bound d))

/-- Check the comparison at both endpoints, including all implicit
classifier premises. A reduct may remove syntax present in the redex. -/
def compareAt (h : Nat) (tel : Telescope) (t r A : Tm) : Bool :=
  checkTelescope h tel && Modal.verify tel t r A &&
    (build tel).any fun Γ => audit h Γ t && audit h Γ r

theorem compare_sound {h tel t r A} (ok : compareAt h tel t r A) :
    ∃ Γ, ContextAt h tel Γ ∧ Comparison Γ t r A ∧
      Safe h Γ t ∧ Safe h Γ r ∧ fits h A = true := by
  simp only [compareAt, Bool.and_eq_true] at ok
  obtain ⟨Γ, built, _, cmp⟩ := Modal.verify_sound ok.1.2
  have bounds := ok.2
  simp only [built, Option.any, Bool.and_eq_true] at bounds
  have left := audit_sound bounds.1
  exact ⟨Γ, context_sound ok.1.1 built, cmp, left, audit_sound bounds.2, left.bound cmp.typed.1⟩

/-! ## Generated point methods -/

open Modal.Match

variable {L : UniverseLimits}

/-- Audit the actual generated abstractions, including the method types.
The index is the position in the checked layout, independent of arm order. -/
def methodTerms {src : Source L} {m tel s} (p : Plan src m tel s)
    (i : Fin p.layout.points.length) :=
  let f := tel.length + p.layout.points.length
  method m f (f - 1 - i.val) s.motive.opened p.layout.points[i] (p.methods i).arm.body

structure BoundedPlan {src : Source L} {m tel s} (p : Plan src m tel s) : Prop where
  context : ContextAt L.height (tel ++ bindings m p.layout) p.ctx
  subject : Safe L.height (lock p.ctx m) s.subject
  motive : Safe L.height (extend p.ctx m (.var (tel.length + p.layout.points.length)))
    s.motive.opened
  goal : Safe L.height p.ctx s.goal
  methods : ∀ i, Safe L.height p.ctx (methodTerms p i).1 ∧
    Safe L.height p.ctx (methodTerms p i).2

def boundPlan {src : Source L} {m tel s} (p : Plan src m tel s) :
    Option (PLift (BoundedPlan p)) := do
  if ok : checkTelescope L.height (tel ++ bindings m p.layout) = true ∧
      audit L.height (lock p.ctx m) s.subject = true ∧
      audit L.height (extend p.ctx m (.var (tel.length + p.layout.points.length)))
        s.motive.opened = true ∧ audit L.height p.ctx s.goal = true ∧
      ∀ i : Fin p.layout.points.length, audit L.height p.ctx (methodTerms p i).1 = true ∧
        audit L.height p.ctx (methodTerms p i).2 = true then
    return ⟨context_sound ok.1 p.built, audit_sound ok.2.1, audit_sound ok.2.2.1,
      audit_sound ok.2.2.2.1, fun i =>
        ⟨audit_sound (ok.2.2.2.2 i).1, audit_sound (ok.2.2.2.2 i).2⟩⟩
  else none

/-- Modal annotations are fixed at installation time. -/
structure Block where
  signature : PointData.Signature
  ascriptions : List PointData.Ascription
  modes : List (List Mode)

structure Prefix (L : UniverseLimits) where
  ordinary : List CheckedDeclaration
  data : List (PointData.Checked L × List (List Mode))

def Prefix.env (p : Prefix L) : PointData.Environment L := ⟨p.ordinary, p.data.map Prod.fst⟩

/-- PointData describes ordinary fields. Every such field needs one
identity annotation. Check this before any lock can mask a mismatch. -/
def Block.ordinary (b : Block) : Prop :=
  b.modes = b.signature.points.map fun p => p.fields.map fun _ => Mode.id

instance (b : Block) : Decidable b.ordinary := by unfold Block.ordinary; infer_instance

def install (p : Prefix L) (b : Block) : Option (Prefix L) := do
  guard (decide b.ordinary)
  let next ← p.env.install b.signature b.ascriptions
  let c ← next.families.head?
  return {p with data := (c, b.modes) :: p.data}

theorem installed {p q : Prefix L} {b} (ok : install p b = some q) :
    b.ordinary ∧ ∃ c, PointData.check L b.signature b.ascriptions = some c ∧ c.data = b.signature ∧
      q = {p with data := (c,b.modes) :: p.data} ∧ b.signature.names.Nodup ∧
      ∀ n ∈ b.signature.names, n ≠ "" ∧ n ∉ p.env.names := by
  have annotations : b.ordinary := by
    by_cases h : b.ordinary
    · exact h
    · simp [install, guard, h] at ok
      cases ok
  refine ⟨annotations, ?_⟩
  cases e : p.env.install b.signature b.ascriptions with
  | none => simp [install, guard, annotations, e] at ok
  | some next =>
    obtain ⟨c, ec, same, _, fam, fresh⟩ := PointData.Environment.installed e
    simp [install, guard, annotations, e, fam] at ok
    exact ⟨c, ec, same, ok.symm, fresh⟩

inductive Error where
  | missing | wrongSource | height | invalidBlock | ordinary
  | pattern (e : Match.Error)
  | split (e : Cases.Error)
  | context | comparison
  deriving DecidableEq, Repr

structure Use where
  index : Nat
  family : DeclarationId
  mode : Mode
  locals : Telescope
  input : Match.Input

structure Applied (p : Prefix L) (u : Use) where
  family : PointData.Checked L
  annotations : List (List Mode)
  resolved : p.data[u.index]? = some (family, annotations)
  named : family.data.source = u.family
  plan : Plan (.points family annotations) u.mode u.locals u.input
  bounded : BoundedPlan plan

def applyAt (p : Prefix L) (u : Use) : Except Error (Applied p u) := do
  match e : p.data[u.index]? with
  | none => throw .missing
  | some (c, anns) =>
    if name : c.data.source = u.family then
      match Match.compile (.points c anns) u.mode u.locals u.input with
      | .error why => throw (.pattern why)
      | .ok plan =>
        let some safe := boundPlan plan | throw .height
        return ⟨c, anns, e, name, plan, safe.down⟩
    else throw .wrongSource

/-! ## Locked splits and ordered replay -/

structure Split where
  locals : Telescope
  cubes : List (Mode × MixedInterval.Kind)
  mode : Mode
  premise : Guard
  target : Tm
  arms : Cases.Split
  boundary : Option Cases.Boundary

def Split.layer (s : Split) : Layer MixedInterval.Kind :=
  fun i => s.cubes[i]?.map fun (m, k) => ⟨m, .id, k⟩

/-- A boundary (when present) is an explicit *local hypothesis*. -/
structure SplitAt (h : Nat) (s : Split) (Γ : Ctx) : Prop where
  context : ContextAt h s.locals Γ
  valid : Cases.Valid s.boundary Γ s.layer s.mode s.premise s.target s.arms
  target : Safe h (lock Γ s.mode) s.target
  left : Safe h (lock Γ s.mode) s.arms.left.term
  right : Safe h (lock Γ s.mode) s.arms.right.term
  localEq : ∀ b, s.boundary = some b → b.Valid Γ s.layer s.mode s.target ∧
    Safe h (lock Γ s.mode) b.lhs ∧ Safe h (lock Γ s.mode) b.rhs

def splitAt (h : Nat) (s : Split) : Except Error (PLift (∃ Γ, SplitAt h s Γ)) := do
  match built : build s.locals with
  | none => throw .context
  | some Γ =>
    match e : Cases.check s.boundary Γ s.layer s.mode s.premise s.target s.arms with
    | some why => throw (.split why)
    | none =>
      let safe := audit h (lock Γ s.mode)
      if ok : checkTelescope h s.locals = true ∧ safe s.target = true ∧
          safe s.arms.left.term = true ∧ safe s.arms.right.term = true then
        have base := context_sound ok.1 built
        have valid := Cases.check_sound e
        match be : s.boundary with
        | none =>
          return ⟨Γ, base, valid, audit_sound ok.2.1, audit_sound ok.2.2.1, audit_sound ok.2.2.2,
            by simp [be]⟩
        | some b =>
          if eq : b.check Γ s.layer s.mode s.target = true ∧ safe b.lhs = true ∧ safe b.rhs = true then
            return ⟨Γ, base, valid, audit_sound ok.2.1, audit_sound ok.2.2.1, audit_sound ok.2.2.2,
              fun b' e' => Option.some.inj (be.symm.trans e') ▸
                And.intro (Cases.Boundary.sound eq.1) ⟨audit_sound eq.2.1, audit_sound eq.2.2⟩⟩
          else throw .context
      else throw .height

inductive Command where
  | declare (b : Block)
  | use (u : Use)
  | split (s : Split)
  | compare (tel : Telescope) (t r A : Tm)

/-- Generated lookups are recorded in order with repetitions. They do
not become ordinary axioms or add any ordinary declaration to the prefix. -/
inductive Checked : Prefix L → List Command → List DeclarationId → Prop where
  | nil {p} : Checked p [] []
  | declare {p q b cmds deps} : install p b = some q → Checked q cmds deps →
      Checked p (.declare b :: cmds) deps
  | use {p u cmds deps} : Applied p u → Checked p cmds deps →
      Checked p (.use u :: cmds) (u.family :: deps)
  | split {p s cmds deps Γ} : SplitAt L.height s Γ → Checked p cmds deps →
      Checked p (.split s :: cmds) deps
  | compare {p tel t r A cmds deps Γ} : ContextAt L.height tel Γ → Comparison Γ t r A →
      Safe L.height Γ t → Safe L.height Γ r → fits L.height A = true →
      Checked p cmds deps → Checked p (.compare tel t r A :: cmds) deps

def execute (p : Prefix L) : (cmds : List Command) →
    Except Error {deps // Checked p cmds deps}
  | [] => .ok ⟨[], .nil⟩
  | .declare b :: cmds => do
    match ok : install p b with
    | none => throw .invalidBlock
    | some q =>
      let tail ← execute q cmds
      return ⟨tail.val, .declare ok tail.property⟩
  | .use u :: cmds => do
    let a ← applyAt p u
    let tail ← execute p cmds
    return ⟨u.family :: tail.val, .use a tail.property⟩
  | .split s :: cmds => do
    let a ← splitAt L.height s
    let tail ← execute p cmds
    return ⟨tail.val, a.down.elim fun _ proof => .split proof tail.property⟩
  | .compare tel t r A :: cmds => do
    if ok : compareAt L.height tel t r A then
      let tail ← execute p cmds
      return ⟨tail.val, by
        obtain ⟨Γ, context, cmp, left, right, bound⟩ := compare_sound ok
        exact .compare context cmp left right bound tail.property⟩
    else throw .comparison

def run (L : UniverseLimits) (ordinary : List (DeclarationSubmission Certificate))
    (cmds : List Command) : Except Error (List CheckedDeclaration × List DeclarationId) :=
  match FullVerify.run [] ordinary with
  | none => .error .ordinary
  | some ds => (execute (L := L) ⟨ds, []⟩ cmds).map (fun result => (ds,result.val))

theorem run_sound {ordinary cmds ds deps} (ok : run L ordinary cmds = .ok (ds, deps)) :
    CheckedHistory Valid [] ds ∧ (∀ d ∈ ds, ReportsValid [] ds d ∧ Proven d) ∧
    Checked (L := L) ⟨ds, []⟩ cmds deps := by
  unfold run at ok
  cases e : FullVerify.run [] ordinary with
  | none => rw [e] at ok; cases ok
  | some history =>
    simp only [e] at ok
    cases f : execute (L := L) ⟨history, []⟩ cmds with
    | error => rw [f] at ok; cases ok
    | ok result =>
      rw [f] at ok
      cases ok
      have valid := FullVerify.run_sound e
      exact ⟨valid.1, fun d hd => ⟨valid.2 d hd, closed_sound e d hd⟩, result.property⟩

end RzkCore.FullVerify.Locked
