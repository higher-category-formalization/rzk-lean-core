import RzkCore.SourceCorrespondence
import RzkCore.DependentSigma
import RzkCore.PathConstructors
import RzkCore.ShapeRealization
import RzkCore.ModalContext

/-!
# Ordinary patterns and resolved fits

Reference fbd8b2676c1aeabdad4ec3fc4df8b0948218584a, match.rzk.md,
TypeCheck/Judgements.hs checkMatch, and TypeCheck/Decl/Data.hs methodTy.
The caller fixes the parsed source, prior declarations and instantiation.
-/

namespace RzkCore.Patterns

open Source

structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

inductive Reason where
  | source | unit | pair | name | duplicate | foreign | missing | arity
  | argument | method | subject | motive | unsupported | explicitPath
  deriving DecidableEq, Repr

structure Error where
  span : Span
  reason : Reason
  deriving DecidableEq, Repr

inductive Pattern where
  | unit (site : Span)
  | bind (site : Span) (name : String)
  | pair (site : Span) (first second : Pattern)
  deriving DecidableEq

/-- Foil/Names.hs desugarTuple and Foil/Convert.hs bindings associate
a tuple to the left, so its last slot is one second projection. -/
def tuple (site : Span) (a b : Pattern) : List Pattern → Pattern
  | [] => .pair site a b
  | c :: cs => tuple site (.pair site a b) c cs

variable {env : Environment}

/-- A local is substituted by a term in the original context. Projecting
the second component uses the actual first projection in its type. -/
structure Value (env : Environment) where
  term : Expr
  ty : Expr
  uses : List Reference
  typed : Derivable env.limits (.hasType env.ctx term ty)

def Value.ofResult {s} (r : Result env s) : Value env :=
  ⟨r.term, r.ty, r.uses, r.typing⟩

structure Binding (env : Environment) where
  site : Span
  name : String
  value : Value env

abbrev Locals (env : Environment) := List (Binding env)

/-- Shared traversal for source values and certificate projections.
The latter delay the scrutinee typing proof until premise replay. -/
def destructWith {V B : Type} (ty : V → Expr)
    (split : (v : V) → (A C : Expr) → ty v = .sigma A C → V × V)
    (bind : Span → String → V → B) (nameOf : B → String)
    (v : V) (acc : List B) : Pattern → Except Error (List B)
  | .unit site => if ty v = .unitType then .ok acc else .error ⟨site, .unit⟩
  | .bind site name =>
    if name = "_" then .ok acc
    else if name.isEmpty || (acc.map nameOf).contains name then .error ⟨site, .name⟩
    else .ok (bind site name v :: acc)
  | .pair site a b =>
    match h : ty v with
    | .sigma A C => do
      let children := split v A C h
      let l ← destructWith ty split bind nameOf children.1 acc a
      destructWith ty split bind nameOf children.2 l b
    | _ => .error ⟨site, .pair⟩

private def Value.components (v : Value env) (A B : Expr) (h : v.ty = .sigma A B) :
    Value env × Value env :=
  have pair : Derivable env.limits (.hasType env.ctx v.term (.sigma A B)) := h ▸ v.typed
  (⟨.fst v.term, A, [], .sigmaFst pair⟩,
   ⟨.snd v.term, B.substTerm env.ctx.cubes (TermSubst.single (.fst v.term)), [], .sigmaSnd pair⟩)

def destruct (v : Value env) (acc : Locals env) : Pattern → Except Error (Locals env) :=
  destructWith Value.ty Value.components Binding.mk Binding.name v acc

def substitute (ok : env.Valid) (locals : Locals env) : Surface → Option (Value env)
  | .localName n =>
    match locals.find? fun b => b.name == n with
    | some b => some {b.value with uses := []}
    | none => (synth ok (.localName n)).map Value.ofResult
  | .imported id => (synth ok (.imported id)).map Value.ofResult
  | .app f x => do
    let u ← substitute ok locals f
    let v ← substitute ok locals x
    match h : u.ty with
    | .pi A B =>
      if hv : v.ty = A then
        some ⟨.app u.term v.term, B.substTerm env.ctx.cubes (TermSubst.single v.term),
          u.uses ++ v.uses, .piApp (h ▸ u.typed) (hv ▸ v.typed)⟩
      else none
    | _ => none

structure Binder where
  sourceSite : Span
  source : Surface
  pattern : Pattern
  bodySite : Span
  body : Surface

structure Expansion (env : Environment) (b : Binder) where
  valid : env.Valid
  scrutinee : Result env b.source
  resolution : synth valid b.source = some scrutinee
  locals : Locals env
  projections : destruct (Value.ofResult scrutinee) [] b.pattern = .ok locals
  value : Value env
  body : substitute valid locals b.body = some value
  scope : value.term.checkScope env.ctx.cubes env.ctx.types.length = true ∧
    value.ty.checkScope env.ctx.cubes env.ctx.types.length = true

def expand (ok : env.Valid) (b : Binder) : Except Error (Expansion env b) :=
  match e : synth ok b.source with
  | none => .error ⟨b.sourceSite, .source⟩
  | some x =>
    match h : destruct (Value.ofResult x) [] b.pattern with
    | .error err => .error err
    | .ok locals =>
      match r : substitute ok locals b.body with
      | none => .error ⟨b.bodySite, .source⟩
      | some v =>
        if hs : v.term.checkScope env.ctx.cubes env.ctx.types.length = true ∧
            v.ty.checkScope env.ctx.cubes env.ctx.types.length = true then
          .ok ⟨ok, x, e, locals, h, v, r, hs⟩
        else .error ⟨b.bodySite, .source⟩

def Expansion.uses {b} (e : Expansion env b) : List Reference :=
  e.scrutinee.uses ++ e.value.uses

theorem scope_subst {b} (e : Expansion env b) {T ρ}
    (u : CheckedTermSubst env.limits env.ctx T ρ) :
    (e.value.term.substTerm env.ctx.cubes ρ).checkScope env.ctx.cubes T.length = true ∧
    (e.value.ty.substTerm env.ctx.cubes ρ).checkScope env.ctx.cubes T.length = true :=
  ⟨Expr.checkScope_substTerm u.scopeProof e.scope.1,
    Expr.checkScope_substTerm u.scopeProof e.scope.2⟩

theorem expansion_subst {b} (e : Expansion env b) {T ρ}
    (u : CheckedTermSubst env.limits env.ctx T ρ) :
    Derivable env.limits (.hasType (env.ctx.retype T)
      (e.value.term.substTerm env.ctx.cubes ρ) (e.value.ty.substTerm env.ctx.cubes ρ)) :=
  e.value.typed.substTerm u

variable {L : UniverseLimits} {G : Context}

theorem unit_pattern {x} (h : Derivable L (.hasType G x .unitType)) :
    Derivable L (.convTerm G x .unit .unitType) := .unitEta h

theorem pair_pattern {A B a b i j} (Aok : Derivable L (.isType G A i))
    (Bok : Derivable L (.isType (G.withTerm A) B j))
    (ha : Derivable L (.hasType G a A))
    (hb : Derivable L (.hasType G b (B.substTerm G.cubes (TermSubst.single a))))
    (bs : B.checkScope G.cubes (G.types.length+1))
    (sa : a.checkScope G.cubes G.types.length)
    (sb : b.checkScope G.cubes G.types.length) :
    Derivable L (.convTerm G (.fst (.pair a b)) a A) ∧
    Derivable L (.convTerm G (.snd (.pair a b)) b
      (B.substTerm G.cubes (TermSubst.single (.fst (.pair a b))))) :=
  ⟨.sigmaFstBeta (.sigmaPair Aok Bok ha hb) ha, .sigmaPairSndBeta Aok Bok ha hb bs sa sb⟩

/-! ## Compilation against a fixed resolved point signature

The prefix supplies a typed local scrutinee, a named result family
and earlier method symbols. Indices and parameters are specialized by
the prefix. An arm in this fragment is a named method applied explicitly
to every field and recursive hypothesis. The syntax for those applications
is the same Surface as for ordinary declarations.
-/

open PointData

structure Arm where
  site : Span
  owner : DeclarationId
  constructor : String
  names : List String
  bodySite : Span
  body : Surface
  deriving DecidableEq

structure Match where
  site : Span
  subjectSite : Span
  motiveSite : Span
  mode : Modal.Mode
  owner : DeclarationId
  subject : Surface
  into : Option Surface
  expected : Option Surface
  arms : List Arm
  deriving DecidableEq

variable {d : Checked L} {P : Parameters d}

inductive Family (P : Parameters d) where
  | dependent (C : Motive P)
  | constant (R : Type)

def Family.motive : Family P → Motive P
  | .dependent C => C
  | .constant R => fun _ _ => R

def Family.mode : Family P → Mode
  | .dependent _ => .induction
  | .constant _ => .recursion

abbrev Method (P : Parameters d) (C : Motive P) (k : Tag d) :=
  ∀ (x : Args P k) (w : WithHypotheses P C k x),
    C (output P k x) (.node k x (fun i => (w i).1))

/-- One resolved instance. The prefix fixes identities and typed
implementations independently of the proposed match. -/
structure Prefix (P : Parameters d) where
  unique : d.data.names.Nodup
  subject : String
  indexName : String
  separate : indexName ≠ subject
  index : At d
  value : Tree P index
  familyName : DeclarationId
  family : Family P
  prior : DeclarationId → Option (Σ k, Method P family.motive k)
  distinct : prior familyName = none

def Prefix.applyIndex (w : Prefix P) (m : Surface) : Surface :=
  if d.data.indexed then .app m (.localName w.indexName) else m

def Prefix.goal (w : Prefix P) : Surface :=
  let applied := w.applyIndex (.imported w.familyName)
  match w.family with
  | .dependent _ => .app applied (.localName w.subject)
  | .constant _ => .imported w.familyName

/-- The pinned release abstracts the subject, never its free index.
Use explicit into for an indexed dependent motive. Omitted motives
cover an unindexed family at the subject or a fixed result type. -/
def plan (_w : Prefix P) (s : Match) : Option (Mode × Surface) :=
  match s.into, s.expected with
  | some m, _ => some (.induction, m)
  | none, some (.app m x) =>
    if !d.data.indexed && decide (x = s.subject) then some (.induction, m) else none
  | none, some (.imported i) => some (.recursion, .imported i)
  | _, _ => none

def fits (w : Prefix P) (s : Match) : Prop :=
  plan w s = some (w.family.mode, .imported w.familyName) ∧
    (s.expected = none ∨ s.expected = some w.goal)

instance (w : Prefix P) (s : Match) : Decidable (fits w s) := by
  unfold fits
  infer_instance

def Arm.applyAll (a : Arm) (id : DeclarationId) :=
  a.names.foldl (fun f x => Surface.app f (.localName x)) (.imported id)

def headId : Surface → Option DeclarationId
  | .localName _ => none
  | .imported id => some id
  | .app f _ => headId f

def candidates (d : Checked L) := d.data.points.map Point.name

structure Selection (w : Prefix P) (s : Match) (k : Tag d) where
  arm : Arm
  present : arm ∈ s.arms
  owner : arm.owner = d.data.source
  name : arm.constructor = (point d k).name
  arity : arm.names.length = (point d k).equation.binders.length
  linear : arm.names.Nodup
  symbol : DeclarationId
  application : arm.body = arm.applyAll symbol
  method : Method P w.family.motive k
  lookup : w.prior symbol = some ⟨k, method⟩

def select (w : Prefix P) (s : Match) (k : Tag d) : Except Error (Selection w s k) :=
  match e : s.arms.find? fun (a : Arm) => decide (a.constructor = (point d k).name) with
  | none => .error ⟨s.site, .missing⟩
  | some a =>
    if h : a.owner = d.data.source then
      if ar : a.names.length = (point d k).equation.binders.length then
        if nd : a.names.Nodup ∧ "" ∉ a.names ∧ "_" ∉ a.names then
          match headId a.body with
          | none => .error ⟨a.bodySite, .method⟩
          | some id =>
            if body : a.body = a.applyAll id then
              match l : w.prior id with
              | none => .error ⟨a.bodySite, .method⟩
              | some ⟨j, m⟩ =>
                if hj : j = k then
                  .ok ⟨a, List.mem_of_find?_eq_some e, h,
                    by have h := List.find?_some e; exact of_decide_eq_true h, ar, nd.1, id, body,
                    hj ▸ m, by subst j; exact l⟩
                else .error ⟨a.bodySite, .method⟩
            else .error ⟨a.bodySite, .argument⟩
        else .error ⟨a.site, .name⟩
      else .error ⟨a.site, .arity⟩
    else .error ⟨a.site, .foreign⟩

private def failed {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def success {ε α : Type} (r : Except ε α) (h : ¬failed r = true) : α :=
  match r with
  | .ok a => a
  | .error _ => False.elim (h rfl)

/-- Check all branches before returning a total family of methods,
including when there are no constructors. -/
def gather {ε : Type} {n} {F : Fin n → Type} (f : ∀ i, Except ε (F i)) :
    Except ε (∀ i, F i) :=
  match h : (List.finRange n).find? (fun i => failed (f i)) with
  | none => .ok fun i => success (f i) (List.find?_eq_none.mp h i (List.mem_finRange i))
  | some i =>
    match e : f i with
    | .error err => .error err
    | .ok _ => by
      have bad := List.find?_some h
      rw [e] at bad
      contradiction

structure Compiled (w : Prefix P) (s : Match) where
  ordinary : s.mode = .id
  subject : s.owner = d.data.source ∧ s.subject = .localName w.subject
  motive : fits w s
  unique : (s.arms.map Arm.constructor).Nodup
  known : ∀ a ∈ s.arms, a.owner = d.data.source ∧ a.constructor ∈ candidates d
  methods : ∀ k : Tag d, Selection w s k

def duplicate : List String → List Arm → Option Span
  | _, [] => none
  | seen, a :: rest =>
    if a.constructor ∈ seen then some a.site else duplicate (a.constructor :: seen) rest

def compile (w : Prefix P) (s : Match) : Except Error (Compiled w s) :=
  if md : s.mode = .id then
    if sub : s.owner = d.data.source ∧ s.subject = .localName w.subject then
      if fam : fits w s then
        if unique : (s.arms.map Arm.constructor).Nodup then
          if all : ∀ a ∈ s.arms, a.owner = d.data.source ∧ a.constructor ∈ candidates d then
            (gather (select w s)).map (Compiled.mk md sub fam unique all)
          else
            let bad := s.arms.find? fun a =>
              decide (a.owner ≠ d.data.source ∨ a.constructor ∉ candidates d)
            .error ⟨(bad.map Arm.site).getD s.site, .foreign⟩
        else .error ⟨(duplicate [] s.arms).getD s.site, .duplicate⟩
      else .error ⟨s.motiveSite, .motive⟩
    else .error ⟨s.subjectSite, .subject⟩
  else .error ⟨s.site, .unsupported⟩

variable {w : Prefix P} {s : Match}

def Compiled.branches (r : Compiled w s) : Branches P w.family.motive :=
  fun k => (r.methods k).method

def dispatch (f : Family P) : Branches P f.motive → ∀ i (t : Tree P i), f.motive i t :=
  match f with
  | .dependent C => fun b => eliminate P C (fromBranches P C b)
  | .constant R => fun b => recurse P (fun _ => R) (fromBranches P (fun _ _ => R) b)

theorem dispatch_eq (f : Family P) (b : Branches P f.motive) :
    dispatch f b = eliminate P f.motive (fromBranches P f.motive b) := by
  cases f <;> rfl

def Compiled.run (r : Compiled w s) : ∀ i (t : Tree P i), w.family.motive i t :=
  dispatch w.family r.branches

def Compiled.value (r : Compiled w s) : w.family.motive w.index w.value :=
  r.run w.index w.value

theorem Compiled.compute (r : Compiled w s) (k : Tag d) (x : Args P k)
    (ts : Children P k x) :
    r.run _ (.node k x ts) =
      (r.methods k).method x (fun i => ⟨ts i, r.run _ (ts i)⟩) := by
  unfold run
  rw [dispatch_eq]
  exact compute_branches P _ r.branches k x ts

theorem arm_unique {xs : List Arm} {a b : Arm}
    (nd : (xs.map Arm.constructor).Nodup) (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : a.constructor = b.constructor) : a = b := by
  induction xs with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | aIn <;> rcases hb with rfl | bIn
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_, bIn, eq.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_, aIn, eq⟩))
    · exact ih nd.2 aIn bIn

theorem Compiled.coverage (r : Compiled w s) (a : Arm) (ha : a ∈ s.arms) :
    ∃ k, (r.methods k).arm = a := by
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp (r.known a ha).2
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
  exact ⟨k, arm_unique r.unique (r.methods k).present ha ((r.methods k).name.trans eq)⟩

theorem head_apply (xs : List String) (f : Surface) :
    headId (xs.foldl (fun g x => Surface.app g (.localName x)) f) = headId f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f (.localName x))

theorem Selection.symbol_eq {k} (a : Selection w s k) : headId a.arm.body = some a.symbol := by
  rw [a.application, Arm.applyAll, head_apply]
  rfl

/-- Permuting whole arms preserves their source sites and the selected
typed bodies. The hypothesis positions inside each arm stay fixed. -/
theorem Compiled.permute {s' : Match} (r : Compiled w s) (r' : Compiled w s')
    (h : s.arms.Perm s'.arms) :
    (∀ k, (r.methods k).arm = (r'.methods k).arm) ∧ r.run = r'.run := by
  have eq (k : Tag d) : (r.methods k).arm = (r'.methods k).arm :=
    arm_unique r.unique (r.methods k).present (h.mem_iff.mpr (r'.methods k).present)
      ((r.methods k).name.trans (r'.methods k).name.symm)
  have methods : r.branches = r'.branches := by
    funext k
    have a := (r.methods k).symbol_eq
    rw [eq, (r'.methods k).symbol_eq] at a
    have b := (r.methods k).lookup
    rw [← Option.some.inj a, (r'.methods k).lookup] at b
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj b)).2.symm
  exact ⟨eq, by unfold run; rw [methods]⟩

/-! ## The guarded one-point signature

A shape branch has a cube binder under a guard. Do not turn it into
an ordinary term field. This entry accepts the explicit family and
the generated guarded method from the prefix.
-/

namespace Guarded

open RealizedShape

variable {J : Cube} {φ : Tope} {f : Formation L G J φ}

structure Inputs (f : Formation L G J φ) where
  owner : DeclarationId
  localName : String
  value : Shape f
  familyId : DeclarationId
  methodId : DeclarationId
  distinct : methodId ≠ familyId
  method : RealizedShape.Method f

private def motiveAt (familyId : DeclarationId) (localName : String) :=
  Surface.app (.imported familyId) (.localName localName)

def goal (w : Inputs f) := motiveAt w.familyId w.localName

/-- Resolve the written match before the derivations for the generic
family and method are available to the certificate checker. -/
structure Spine (owner : DeclarationId) (localName : String)
    (familyId methodId : DeclarationId) (s : Match) where
  mode : s.mode = .id
  subject : s.owner = owner ∧ s.subject = .localName localName
  motive : s.into = some (.imported familyId) ∧
    (s.expected = none ∨ s.expected = some (motiveAt familyId localName))
  arm : Arm
  only : s.arms = [arm]
  constructor : arm.owner = owner ∧ arm.constructor = "point"
  unary : arm.names.length = 1 ∧ "" ∉ arm.names ∧ "_" ∉ arm.names
  body : arm.body = arm.applyAll methodId

def checkSpine (owner : DeclarationId) (localName : String)
    (familyId methodId : DeclarationId) (s : Match) :
    Except Error (Spine owner localName familyId methodId s) :=
  if md : s.mode = .id then
    if sub : s.owner = owner ∧ s.subject = .localName localName then
      if fam : s.into = some (.imported familyId) ∧
          (s.expected = none ∨ s.expected = some (motiveAt familyId localName)) then
        match e : s.arms with
        | [] => .error ⟨s.site, .missing⟩
        | [a] =>
          if c : a.owner = owner ∧ a.constructor = "point" then
            if ar : a.names.length = 1 ∧ "" ∉ a.names ∧ "_" ∉ a.names then
              if b : a.body = a.applyAll methodId then .ok ⟨md, sub, fam, a, e, c, ar, b⟩
              else .error ⟨a.bodySite, .argument⟩
            else .error ⟨a.site, .arity⟩
          else .error ⟨a.site, .foreign⟩
        | a :: b :: _ =>
          if a.owner ≠ owner ∨ a.constructor ≠ "point" then .error ⟨a.site, .foreign⟩
          else if b.owner ≠ owner ∨ b.constructor ≠ "point" then .error ⟨b.site, .foreign⟩
          else .error ⟨b.site, .duplicate⟩
      else .error ⟨s.motiveSite, .motive⟩
    else .error ⟨s.subjectSite, .subject⟩
  else .error ⟨s.site, .unsupported⟩

structure Applied (w : Inputs f) (s : Match) extends
    Spine w.owner w.localName w.familyId w.methodId s

def compile (w : Inputs f) (s : Match) : Except Error (Applied w s) :=
  (checkSpine w.owner w.localName w.familyId w.methodId s).map Applied.mk

def Applied.term {w : Inputs f} (_ : Applied w s) := w.method.apply w.value

theorem Applied.checked {w : Inputs f} (a : Applied w s) :
    Derivable L (.hasType G a.term (w.method.motive w.value)) ∧
    Derivable L (.convTerm G a.term (w.method.result w.value) (w.method.motive w.value)) :=
  ⟨w.method.apply_typed _, w.method.beta _⟩

end Guarded

/-- The declaration kind belongs to the fixed prefix, never to the
candidate match. A point prefix of a path signature is insufficient
for elimination. Path methods must be supplied and checked separately. -/
inductive Resolved (L : UniverseLimits) where
  | ordinary {d : Checked L} {P : Parameters d} (w : Prefix P)
  | shape {G J φ} {f : RealizedShape.Formation L G J φ} (w : Guarded.Inputs f)
  | higher {env : PointData.Environment L} (sig : PathData.Signature)
      (ok : PathData.Checked env sig)

def Resolved.Output (s : Match) : Resolved L → Type
  | .ordinary w => Compiled w s
  | .shape w => Guarded.Applied w s
  | .higher .. => Empty

def elaborateMatch (s : Match) (target : Resolved L) : Except Error (target.Output s) :=
  match target with
  | .ordinary w => compile w s
  | .shape w => Guarded.compile w s
  | .higher sig _ =>
    if s.mode ≠ .id then .error ⟨s.site, .unsupported⟩
    else if s.owner ≠ sig.data.source then .error ⟨s.subjectSite, .subject⟩
    else .error ⟨s.site, .explicitPath⟩

end RzkCore.Patterns
