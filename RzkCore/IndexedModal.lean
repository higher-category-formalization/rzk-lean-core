import RzkCore.LockedReplay

/-!
# Modal induction with one index and one nullary constructor

Rzk 575d5954fec92e539f05511b2c7c1c9c3bc1ddf1, TypeCheck/Decl/Data.hs
(motiveSort, method types and elimTail), happy-match-modal.rzk (Tagged, Id).

A declaration has plain term parameters, one small type I over the
parameters and one point j : I. Its family D and constructor k at those
parameters are opaque locals D : I → U₀ and k : D j. The parameter,
index and subject binders of induction inherit the selected modality.
This checks the premises for a *fixed parameter instance*. The point
interpretation at the end states the semantic hypothesis separately.
-/

namespace RzkCore.FullVerify.IndexedModal

open Modal Modal.Layer Locked

variable {L : UniverseLimits}

/-- Newest parameter first. Each annotation is in the earlier prefix.
Only parameters are in scope for indexType and point, so neither the
family nor its constructor can occur recursively. -/
structure Block where
  source : DeclarationId
  constructorName : String
  params : List Tm
  indexType : Tm
  point : Tm
  deriving DecidableEq

def Block.names (b : Block) : List String :=
  PointData.generatedNames b.source.name [b.constructorName]

def Block.parameters (b : Block) (m : Mode) : Telescope :=
  b.params.map fun A => (m, A)

def Block.bindings (b : Block) (m : Mode) : Telescope :=
  [(m, .app .id (.var 0) (b.point.ren Nat.succ)),
   (m, .pi .id b.indexType (.univ 0))] ++ b.parameters m

/-- Installation checks both the independent point and the two generated
signatures. Modal uses rebuild the signatures under their own locks. -/
structure Entry (L : UniverseLimits) where
  block : Block
  ctx : Ctx
  built : build (block.parameters .id) = some ctx
  params : ContextAt L.height (block.parameters .id) ctx
  indexType : Has ctx block.indexType (.univ 0)
  point : Has ctx block.point block.indexType
  indexBound : Safe L.height ctx block.indexType
  pointBound : Safe L.height ctx block.point
  generated : ∃ Γ, build (block.bindings .id) = some Γ ∧ ContextAt L.height (block.bindings .id) Γ

def check (L : UniverseLimits) (b : Block) : Option {e : Entry L // e.block = b} := do
  match bp : build (b.parameters .id), bg : build (b.bindings .id) with
  | some Γ, some Δ =>
    if ok : checkTelescope L.height (b.parameters .id) = true ∧
        infer Γ b.indexType = some (.univ 0) ∧ infer Γ b.point = some b.indexType ∧
        audit L.height Γ b.indexType = true ∧ audit L.height Γ b.point = true ∧
        checkTelescope L.height (b.bindings .id) = true then
      return ⟨⟨b, Γ, bp, context_sound ok.1 bp, infer_sound ok.2.1, infer_sound ok.2.2.1,
        audit_sound ok.2.2.2.1, audit_sound ok.2.2.2.2.1,
        Δ, bg, context_sound ok.2.2.2.2.2 bg⟩, rfl⟩
    else none
  | _, _ => none

abbrev Prefix (L : UniverseLimits) := List (Entry L)

def names (prior : Prefix L) := prior.flatMap fun e => e.block.names

def separate (prior : Prefix L) (newNames : List String) : Bool :=
  newNames.all fun n => !(names prior).contains n

def ready (p : Locked.Prefix L) (prior : Prefix L) (b : Block) : Prop :=
  b.names.Nodup ∧ separate prior b.names ∧
    b.names.all (fun n => !n.isEmpty && !p.env.names.contains n) = true

instance (p : Locked.Prefix L) (prior : Prefix L) (b : Block) :
    Decidable (ready p prior b) := by unfold ready; infer_instance

def install (p : Locked.Prefix L) (prior : Prefix L) (b : Block) :
    Option (Prefix L) :=
  if ready p prior b then (check L b).map fun e => e.val :: prior else none

theorem installed {p : Locked.Prefix L} {prior next : Prefix L} {b : Block}
    (ok : install p prior b = some next) :
    ready p prior b ∧ ∃ e, check L b = some e ∧ e.val.block = b ∧ next = e.val :: prior := by
  unfold install at ok
  split at ok <;> try contradiction
  obtain ⟨e, h, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨by assumption, e, h, e.property, rfl⟩

structure Use where
  index : Nat
  family : DeclarationId
  mode : Mode
  locals : Telescope
  argument : Tm
  subject : Tm
  motive : Tm
  arms : List Match.Arm
  goal : Tm

/-- Slots in the full context, including the locals introduced by the use.
The application D i has ordinary argument mode even under a modal lock. -/
def Use.ctor (u : Use) := Tm.var u.locals.length
def Use.fiber (u : Use) (i : Tm) := Tm.app .id (.var (u.locals.length + 1)) i
def Use.liftParams (u : Use) (t : Tm) := t.ren fun i => u.locals.length + 2 + i
def Use.domain (u : Use) (b : Block) := u.liftParams b.indexType
def Use.point (u : Use) (b : Block) := u.liftParams b.point
def Use.over (u : Use) := Tm.app .id (.var (u.locals.length + 2)) (.var 0)

def Use.motiveTerm (u : Use) (b : Block) (B : Tm) :=
  Tm.lam u.mode (u.domain b) (.lam u.mode u.over B)

def Use.motiveType (u : Use) (b : Block) :=
  Tm.pi u.mode (u.domain b) (.pi u.mode u.over (.univ 0))

def Use.motiveCtx (u : Use) (b : Block) (Γ : Ctx) :=
  extend (extend Γ u.mode (u.domain b)) u.mode u.over

/-- First substitute the index underneath the subject binder. Then
discharge the subject. Neither substitution captures surrounding locals. -/
def specialize (B i x : Tm) :=
  (B.sub (Tm.up (Tm.single i))).sub (Tm.single x)

theorem specialize_eq (B i x : Tm) :
    specialize B i x = B.sub (fun
      | 0 => x
      | 1 => i
      | j+2 => .var j) := by
  rw [specialize, Tm.sub_comp]
  congr 1
  funext j
  match j with
  | 0 => rfl
  | 1 =>
    change (i.ren Nat.succ).sub (Tm.single x) = i
    rw [Tm.sub_ren]
    exact Tm.sub_id i
  | _+2 => rfl

theorem specialize_typed {u : Use} {b : Block} {Γ B i x}
    (body : Has (u.motiveCtx b Γ) B (.univ 0))
    (arg : Has (lock Γ u.mode) i (u.domain b))
    (subj : Has (lock Γ u.mode) x (u.fiber i)) :
    Has Γ (specialize B i x) (.univ 0) := by
  have bind := body.subst ((Admissible.one arg).bind u.mode u.over)
  exact bind.subst (.one subj)

structure Typed (h : Nat) (Γ : Ctx) (t A : Tm) : Prop where
  has : Has Γ t A
  bound : Safe h Γ t

private def checkBound (h : Nat) {Γ : Ctx} {t A : Tm} (typed : Has Γ t A) :
    Except Locked.Error (PLift (Typed h Γ t A)) := do
  if ok : audit h Γ t then return ⟨typed, audit_sound ok⟩
  else throw .height

private def certify (h : Nat) (Γ : Ctx) (t A : Tm) (err : Match.Error) :
    Except Locked.Error (PLift (Typed h Γ t A)) := do
  if eq : infer Γ t = some A then checkBound h (infer_sound eq)
  else throw (.pattern err)

/-- Rule premises at the resolved declaration. Both applications D j and D i
and both specializations are audited, even for a constant motive. -/
structure Plan (h : Nat) (b : Block) (u : Use) where
  modal : u.mode ≠ .id
  ctx : Ctx
  built : build (u.locals ++ b.bindings u.mode) = some ctx
  context : ContextAt h (u.locals ++ b.bindings u.mode) ctx
  parameters : ∀ i : Fin b.params.length, ∃ A,
    Typed h (lock ctx u.mode) (u.liftParams (.var i)) A
  domain : Typed h (lock ctx u.mode) (u.domain b) (.univ 0)
  point : Typed h (lock ctx u.mode) (u.point b) (u.domain b)
  pointType : Typed h (lock ctx u.mode) (u.fiber (u.point b)) (.univ 0)
  constructorTerm : Typed h (lock ctx u.mode) u.ctor (u.fiber (u.point b))
  argument : Typed h (lock ctx u.mode) u.argument (u.domain b)
  subjectType : Typed h (lock ctx u.mode) (u.fiber u.argument) (.univ 0)
  subject : Typed h (lock ctx u.mode) u.subject (u.fiber u.argument)
  body : Tm
  explicit : u.motive = u.motiveTerm b body
  motive : Typed h ctx u.motive (u.motiveType b)
  motiveType : Typed h ctx (u.motiveType b) (.univ 1)
  family : Typed h (u.motiveCtx b ctx) body (.univ 0)
  branch : Tm
  coverage : u.arms = [⟨b.constructorName, [], branch⟩]
  target : Typed h ctx (specialize body (u.point b) u.ctor) (.univ 0)
  method : Typed h ctx branch (specialize body (u.point b) u.ctor)
  exactGoal : u.goal = specialize body u.argument u.subject
  goal : Typed h ctx u.goal (.univ 0)

private def parametersAt (h : Nat) (Γ : Ctx) (b : Block) (u : Use) :
    Except Locked.Error (PLift (∀ i : Fin b.params.length, ∃ A,
      Typed h (lock Γ u.mode) (u.liftParams (.var i)) A)) := do
  if ok : ∀ i : Fin b.params.length,
      audit h (lock Γ u.mode) (u.liftParams (.var i)) = true then
    return ⟨fun i => by
      have s := audit_sound (ok i)
      obtain ⟨A, typed, _⟩ := s.all _ (u.liftParams (.var i))
        (by rw [occurrences.eq_def]; exact .head _)
      exact ⟨A, typed, s⟩⟩
  else throw .height

private def motiveBody (b : Block) (u : Use) :
    Except Locked.Error {B // u.motive = u.motiveTerm b B} := do
  match u.motive with
  | .lam _ _ (.lam _ _ B) =>
    if eq : u.motive = u.motiveTerm b B then return ⟨B, eq⟩
    else throw (.pattern .motive)
  | _ => throw (.pattern .motive)

private def branchBody (b : Block) (u : Use) :
    Except Locked.Error {t // u.arms = [⟨b.constructorName, [], t⟩]} := do
  match e : u.arms with
  | [arm] =>
    if name : arm.name = b.constructorName then
      if arity : arm.modes = [] then
        return ⟨arm.body, by rw [e, ← name, ← arity]⟩
      else throw (.pattern .fields)
    else throw (.pattern .branches)
  | _ => throw (.pattern .branches)

def compile (h : Nat) (b : Block) (u : Use) : Except Locked.Error (Plan h b u) := do
  if ordinary : u.mode = .id then throw (.pattern .ordinary)
  else
    match built : build (u.locals ++ b.bindings u.mode) with
    | none => throw .context
    | some Γ =>
      if ok : checkTelescope h (u.locals ++ b.bindings u.mode) then
        let locked := certify h (lock Γ u.mode)
        let params ← parametersAt h Γ b u
        let domain ← locked (u.domain b) (.univ 0) .signature
        let point ← locked (u.point b) (u.domain b) .signature
        let atPoint ← locked (u.fiber (u.point b)) (.univ 0) .signature
        let ctor ← locked u.ctor (u.fiber (u.point b)) .signature
        let arg ← locked u.argument (u.domain b) .subject
        let atArg ← locked (u.fiber u.argument) (.univ 0) .subject
        let subj ← locked u.subject (u.fiber u.argument) .subject
        let B ← motiveBody b u
        let mot ← certify h Γ u.motive (u.motiveType b) .motive
        let sort ← certify h Γ (u.motiveType b) (.univ 1) .motive
        let family ← certify h (u.motiveCtx b Γ) B.val (.univ 0) .motive
        let arm ← branchBody b u
        let target := specialize B.val (u.point b) u.ctor
        let formed ← checkBound h (specialize_typed family.down.has point.down.has ctor.down.has)
        let method ← certify h Γ arm.val target .body
        if out : u.goal = specialize B.val u.argument u.subject then
          let goal ← checkBound h (t := u.goal) (by
            rw [out]
            exact specialize_typed family.down.has arg.down.has subj.down.has)
          return ⟨ordinary, Γ, built, context_sound ok built, params.down,
            domain.down, point.down, atPoint.down, ctor.down, arg.down, atArg.down,
            subj.down, B.val, B.property, mot.down, sort.down, family.down, arm.val,
            arm.property, formed.down, method.down, out, goal.down⟩
        else throw (.pattern .result)
      else throw .height

structure Applied (prior : Prefix L) (u : Use) where
  entry : Entry L
  resolved : prior[u.index]? = some entry
  named : entry.block.source = u.family
  plan : Plan L.height entry.block u

def applyAt (prior : Prefix L) (u : Use) : Except Locked.Error (Applied prior u) := do
  match found : prior[u.index]? with
  | none => throw .missing
  | some e =>
    if same : e.block.source = u.family then
      let plan ← compile L.height e.block u
      return ⟨e, found, same, plan⟩
    else throw .wrongSource

def Use.inductor (u : Use) : DeclarationId :=
  let pre := match u.mode with
    | .id => "" | .flat => "b-" | .sharp => "sharp-" | .op => "op-"
  {u.family with name := "ind-" ++ pre ++ u.family.name}

theorem Applied.reserved {prior : Prefix L} {u} (a : Applied prior u) :
    u.inductor.name ∈ names prior := by
  apply List.mem_flatMap.mpr
  refine ⟨a.entry, List.mem_of_getElem? a.resolved, ?_⟩
  unfold Use.inductor
  rw [← a.named]
  cases u.mode <;> simp [Block.names, PointData.generatedNames]

theorem Plan.compute {h b u} (p : Plan h b u)
    (arg : u.argument = u.point b) (subj : u.subject = u.ctor) :
    Typed h p.ctx p.branch u.goal := by
  rw [p.exactGoal, arg, subj]
  exact p.method

/-! ## Conditional interpretation

A free point has exactly one constructor at j. For instance, Id A a
has this interpretation with I = A and j = a. The lock semantics and
an interpretation of the local modal terms respecting specialization
remain hypotheses. There is no assumption of a match operation.
-/

inductive Fiber {I : Type} (j : I) : I → Type where
  | point : Fiber j j

def eliminate {I : Type} {j : I} (C : (i : I) → Fiber j i → Type)
    (method : C j .point) : (i : I) → (x : Fiber j i) → C i x
  | _, .point => method

variable {h : Nat} {b : Block} {u : Use}

structure Realization (p : Plan h b u) where
  carrier : Type
  index : (i : Tm) → Has (lock p.ctx u.mode) i (u.domain b) → carrier
  element : ∀ i (hi : Has (lock p.ctx u.mode) i (u.domain b)) x,
    Has (lock p.ctx u.mode) x (u.fiber i) → Fiber (index _ p.point.has) (index i hi)
  constructor_eq : element _ p.point.has _ p.constructorTerm.has = .point
  motive : (i : carrier) → Fiber (index _ p.point.has) i → Type
  denote : Tm → Type
  term : ∀ {t A}, Typed h p.ctx t A → denote A
  subst : ∀ i hi x hx, denote (specialize p.body i x) = motive (index i hi) (element i hi x hx)

namespace Realization

variable {p : Plan h b u} (r : Realization p)

theorem methodType :
    r.denote (specialize p.body (u.point b) u.ctor) = r.motive (r.index _ p.point.has) .point := by
  rw [r.subst _ p.point.has _ p.constructorTerm.has, r.constructor_eq]

theorem goalType :
    r.denote u.goal = r.motive (r.index _ p.argument.has) (r.element _ p.argument.has _ p.subject.has) := by
  rw [p.exactGoal, r.subst _ p.argument.has _ p.subject.has]

def run : r.denote u.goal :=
  cast r.goalType.symm (eliminate r.motive (cast r.methodType (r.term p.method)) _ _)

theorem compute (arg : u.argument = u.point b) (subj : u.subject = u.ctor) :
    HEq r.run (r.term p.method) := by
  unfold run
  apply HEq.trans (cast_heq _ _)
  have eval (i : Tm) (hi : Has (lock p.ctx u.mode) i (u.domain b))
      (x : Tm) (hx : Has (lock p.ctx u.mode) x (u.fiber i))
      (ei : i = u.point b) (ex : x = u.ctor) :
      HEq (eliminate r.motive (cast r.methodType (r.term p.method)) (r.index i hi)
        (r.element i hi x hx)) (r.term p.method) := by
    subst i x
    rw [r.constructor_eq]
    exact cast_heq _ _
  exact eval _ p.argument.has _ p.subject.has arg subj

end Realization

end RzkCore.FullVerify.IndexedModal
