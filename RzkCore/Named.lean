import RzkCore.OrderedShape

/-!
# Instantiating an earlier ordinary declaration under a lock

The ordinary declaration is an open term with its parameters in the
telescope. Its proposed annotated body and type must project to that
exact judgment. We check those annotations in the ordinary modes of
Modal.Has, then substitute the entire argument spine in the actual
locked target. This does not make a new variable accessible.

The variable and application conventions follow TypeCheck/Context.hs
and TypeCheck/Judgements.hs at fbd8b267 and 575d5954. This is replay of
resolved open definitions. Source generalization and unfolding are
outside the check.
-/

namespace RzkCore.FullVerify.Named

open Modal Modal.Layer Locked

/-- The common fragment uses literal levels and ordinary binders. -/
def literal : Nat → Level
  | 0 => .zero
  | i+1 => .succ (literal i)

/-- The ordinary syntax omits the carrier of reflexivity and the
annotations on a pair. Even those annotations must be ordinary. -/
def projectTerm : Tm → Option Expr
  | .var i => some (.var i)
  | .univ i => some (.univ (literal i))
  | .unitType => some .unitType
  | .unit => some .unit
  | .identity A a x => return .id (← projectTerm A) (← projectTerm a) (← projectTerm x)
  | .refl A a => do
      let _ ← projectTerm A
      return .refl (← projectTerm a)
  | .idJ A a C d x p =>
      return .idElim (← projectTerm A) (← projectTerm a) (← projectTerm C)
        (← projectTerm d) (← projectTerm x) (← projectTerm p)
  | .pi .id A B => return .pi (← projectTerm A) (← projectTerm B)
  | .sigma .id A B => return .sigma (← projectTerm A) (← projectTerm B)
  | .lam .id A b => return .lam (← projectTerm A) (← projectTerm b)
  | .app .id f a => return .app (← projectTerm f) (← projectTerm a)
  | .pair .id A B a b => do
      let _ ← projectTerm A
      let _ ← projectTerm B
      return .pair (← projectTerm a) (← projectTerm b)
  | .fst p => return .fst (← projectTerm p)
  | .snd p => return .snd (← projectTerm p)
  | _ => none

/-- Parameters and images are newest first. Each parameter type lives
in the older prefix, each image in the full target. -/
structure Use where
  source : DeclarationUse
  params : List Tm
  body : Tm
  type : Tm
  locals : Telescope
  mode : Mode
  args : List Tm
  term : Tm
  result : Tm

def Use.project (u : Use) : Option Judgment := do
  let types ← u.params.mapM fun A => do return (Modality.id, ← projectTerm A)
  return .hasType ⟨[], [], types⟩ (← projectTerm u.body) (← projectTerm u.type)

def telescope (params : List Tm) : Telescope := params.map fun A => (.id, A)

def images : List Tm → Tm.Sub
  | [] => Tm.var
  | a :: args => fun
    | 0 => a
    | i+1 => images args i

/-- Check even parameters that disappear from the specialized body and type. -/
inductive Spine (h : Nat) (Δ : Ctx) : List Tm → List Tm → Prop where
  | nil : Spine h Δ [] []
  | cons {A a params args} :
      Spine h Δ params args → Has Δ a (A.sub (images args)) →
      Safe h Δ a → Safe h Δ (A.sub (images args)) →
      Spine h Δ (A :: params) (a :: args)

def checkSpine (h : Nat) (Δ : Ctx) : List Tm → List Tm → Bool
  | [], [] => true
  | A :: params, a :: args =>
      let B := A.sub (images args)
      checkSpine h Δ params args && decide (infer Δ a = some B) && audit h Δ a && audit h Δ B
  | _, _ => false

variable {h : Nat} {Γ Δ : Ctx} {params args : List Tm}

theorem checkSpine_sound (ok : checkSpine h Δ params args) : Spine h Δ params args := by
  induction params generalizing args with
  | nil => cases args <;> first | exact .nil | contradiction
  | cons A params ih =>
    cases args with
    | nil => contradiction
    | cons a args =>
      simp only [checkSpine, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact .cons (ih ok.1.1.1) (infer_sound ok.1.1.2) (audit_sound ok.1.2) (audit_sound ok.2)

theorem Spine.length (s : Spine h Δ params args) : args.length = params.length := by
  induction s with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg Nat.succ ih

/-- A spine checked at the target stage works at every future lock of
the source. Ordinary parameter access is exactly what permits relaxation. -/
theorem Spine.admissible (s : Spine h Δ params args)
    (built : build (telescope params) = some Γ) : Admissible Γ Δ (images args) := by
  induction s generalizing Γ with
  | nil =>
    cases built
    intro n i B e
    cases e
  | @cons A a params args _ typed _ _ ih =>
    simp only [telescope, List.map_cons, build, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at built
    obtain ⟨Θ, old, _, _, rfl⟩ := built
    have cancel (B : Tm) : (B.ren Nat.succ).sub (images (a :: args)) = B.sub (images args) := by
      rw [Tm.sub_ren]
      rfl
    intro n i B e
    cases i with
    | zero =>
      rw [read_zero] at e
      split at e <;> try contradiction
      next access =>
        cases e
        rw [cancel]
        exact Has.relax (Γ := Δ) (t := a) (by simpa using typed) access
    | succ i =>
      rw [read_succ, Option.map_eq_some_iff] at e
      obtain ⟨C, eq, rfl⟩ := e
      rw [cancel]
      exact ih old n i C eq

/-- The annotated source is checked before specialization. In particular
a substitution cannot hide an invalid annotation by identifying variables. -/
structure At (h : Nat) (u : Use) (Γ Δ : Ctx) : Prop where
  ordinary : u.project = some u.source.expected
  sourceBuilt : build (telescope u.params) = some Γ
  sourceContext : ContextAt h (telescope u.params) Γ
  body : Has Γ u.body u.type
  bodySafe : Safe h Γ u.body
  targetBuilt : build u.locals = some Δ
  targetContext : ContextAt h u.locals Δ
  spine : Spine h (lock Δ u.mode) u.params u.args
  term : u.term = u.body.sub (images u.args)
  result : u.result = u.type.sub (images u.args)
  safe : Safe h (lock Δ u.mode) u.term

variable {u : Use}

theorem At.admissible (ok : At h u Γ Δ) :
    Admissible Γ (lock Δ u.mode) (images u.args) :=
  ok.spine.admissible ok.sourceBuilt

theorem At.typed (ok : At h u Γ Δ) : Has (lock Δ u.mode) u.term u.result := by
  rw [ok.term, ok.result]
  exact ok.body.subst ok.admissible

/-- The specialized declaration may also be introduced at the enclosing stage. -/
theorem At.intro (ok : At h u Γ Δ) :
    Has Δ (.intro u.mode u.term) (.box u.mode u.result) :=
  .intro ok.typed

/-- The bounded conclusion is at the lock. Introducing a box outside
it has one additional cost, the classifier of the resulting box. -/
theorem At.introSafe_iff (ok : At h u Γ Δ) :
    Safe h Δ (.intro u.mode u.term) ↔ available h Δ (.box u.mode u.result) := by
  refine ⟨fun p => p.availableType ok.intro, fun a => ⟨ok.safe.small, ?_⟩⟩
  intro Ξ t mem
  rw [occurrences.eq_def, List.mem_cons] at mem
  rcases mem with eq | rest
  · cases eq
    exact ⟨_, ok.intro, a⟩
  · exact ok.safe.all Ξ t rest

def Valid (h : Nat) (u : Use) : Prop := ∃ Γ Δ, At h u Γ Δ

variable {L : UniverseLimits} {ds : List CheckedDeclaration}

structure Applied (L : UniverseLimits) (ds : List CheckedDeclaration) (u : Use) : Prop where
  resolved : Shapes.resolves L ds u.source
  valid : Valid L.height u

theorem Applied.sound (ok : Applied L ds u) (history : ∀ d ∈ ds, Proven d) :
    Derivable (Shapes.bounds L) u.source.expected ∧ Valid L.height u :=
  ⟨Shapes.resolved ok.resolved history, ok.valid⟩

inductive Error where
  | ordinary | missing | context | source | arguments | result | height
  deriving DecidableEq, Repr

def applyAt (L : UniverseLimits) (ds : List CheckedDeclaration) (u : Use) :
    Except Error (PLift (Applied L ds u)) := do
  if plain : u.project = some u.source.expected then
    if found : Shapes.resolves L ds u.source then
      match src : build (telescope u.params), dst : build u.locals with
      | some Γ, some Δ =>
        if ctx : checkTelescope L.height (telescope u.params) = true ∧
            checkTelescope L.height u.locals = true then
          if body : infer Γ u.body = some u.type ∧ audit L.height Γ u.body = true then
            if spine : checkSpine L.height (lock Δ u.mode) u.params u.args then
              if exactOut : u.term = u.body.sub (images u.args) ∧
                  u.result = u.type.sub (images u.args) then
                if small : audit L.height (lock Δ u.mode) u.term then
                  return ⟨found, Γ, Δ, plain, src, context_sound ctx.1 src,
                    infer_sound body.1, audit_sound body.2, dst, context_sound ctx.2 dst,
                    checkSpine_sound spine, exactOut.1, exactOut.2, audit_sound small⟩
                else throw .height
              else throw .result
            else throw .arguments
          else throw .source
        else throw .context
      | _, _ => throw .context
    else throw .missing
  else throw .ordinary

end RzkCore.FullVerify.Named
