import RzkCore.Inductive
import RzkCore.Identity
import RzkCore.Conversion

/-!
# Unindexed point and path declarations

Rzk fbd8b2676c1aeabdad4ec3fc4df8b0948218584a,
TypeCheck/Decl.hs (endpoint validation) and TypeCheck/Decl/Data.hs
(methodTy and computeTy). One path constructor follows a checked point
prefix. Path fields may themselves be points. The parameters include
a vector of small types and a vector of maps between them.
-/

namespace RzkCore.PathData

inductive Slot where
  | param (i : Nat)
  | self
  | higher
  deriving DecidableEq, Repr

def Slot.valid (n : Nat) : Slot → Bool
  | .param i => decide (i < n)
  | .self => true
  | .higher => false

structure Arrow where
  src : Nat
  tgt : Nat
  deriving DecidableEq, Repr

/-- A name resolved in the earlier parameter or point telescope.
Neither path constructors nor generated computation names occur here. -/
inductive Head where
  | map (i : Nat)
  | point (i : Nat)
  deriving DecidableEq, Repr

mutual
inductive Term where
  | var (i : Nat)
  | app (h : Head) (args : Args)
  deriving DecidableEq, Repr
inductive Args where
  | nil
  | cons (a : Term) (rest : Args)
  deriving DecidableEq, Repr
end

structure Signature where
  data : PointData.Signature
  maps : List Arrow
  path : String
  fields : List Slot
  carrier : DeclarationId
  params : List Nat
  dimension : Nat
  left : Term
  right : Term
  deriving DecidableEq

def slot : PointData.Field → Slot
  | .element i => .param i
  | .child _ => .self
  | _ => .higher

/-- All applications use the declared uniform parameter spine implicitly. -/
def lookup (s : Signature) : Head → Option (List Slot × Slot)
  | .map i => s.maps[i]?.map fun a => ([.param a.src], .param a.tgt)
  | .point i => s.data.points[i]?.map fun p => (p.fields.map slot, .self)

mutual
def infer (s : Signature) (Γ : List Slot) : Term → Option Slot
  | .var i => Γ[i]?
  | .app h as =>
    match lookup s h with
    | some (fs, r) => if checkArgs s Γ as fs then some r else none
    | none => none

def checkArgs (s : Signature) (Γ : List Slot) : Args → List Slot → Bool
  | .nil, [] => true
  | .cons a as, f :: fs => infer s Γ a == some f && checkArgs s Γ as fs
  | _, _ => false
end

mutual
inductive Typed (s : Signature) (Γ : List Slot) : Term → Slot → Prop where
  | var {i a} : Γ[i]? = some a → Typed s Γ (.var i) a
  | app {h as fs r} : lookup s h = some (fs, r) → Supplied s Γ as fs → Typed s Γ (.app h as) r
inductive Supplied (s : Signature) (Γ : List Slot) : Args → List Slot → Prop where
  | nil : Supplied s Γ .nil []
  | cons {t ts a fs} : Typed s Γ t a → Supplied s Γ ts fs → Supplied s Γ (.cons t ts) (a :: fs)
end

variable {s : Signature} {Γ Δ : List Slot} {t : Term} {a : Slot} {ts : Args} {fs : List Slot}

mutual
theorem infer_sound {t : Term} {a : Slot} (e : infer s Γ t = some a) : Typed s Γ t a := by
  cases t with
  | var i => exact .var e
  | app h as =>
    simp only [infer] at e
    split at e
    next fs r ok =>
      split at e
      next arg =>
        cases e
        exact .app ok (checkArgs_sound arg)
      contradiction
    contradiction
termination_by structural t

theorem checkArgs_sound {ts : Args} {fs : List Slot} (e : checkArgs s Γ ts fs = true) : Supplied s Γ ts fs := by
  cases ts <;> cases fs <;> simp [checkArgs] at e
  · exact .nil
  · exact .cons (infer_sound e.1) (checkArgs_sound e.2)
termination_by structural ts
end

mutual
def Term.subst (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .app h as => .app h (as.subst σ)
def Args.subst (σ : Nat → Term) : Args → Args
  | .nil => .nil
  | .cons t ts => .cons (t.subst σ) (ts.subst σ)
end

def Substitution (s : Signature) (Δ Γ : List Slot) (σ : Nat → Term) : Prop :=
  ∀ i b, Γ[i]? = some b → Typed s Δ (σ i) b

variable {σ : Nat → Term}
mutual
theorem Typed.subst {t : Term} {a : Slot} (e : Typed s Γ t a) (h : Substitution s Δ Γ σ) :
    Typed s Δ (t.subst σ) a := by
  cases e with
  | var hi => exact h _ _ hi
  | app ok args => exact .app ok (Supplied.subst args h)
termination_by structural t

theorem Supplied.subst {ts : Args} {fs : List Slot} (e : Supplied s Γ ts fs) (h : Substitution s Δ Γ σ) :
    Supplied s Δ (ts.subst σ) fs := by
  cases e with
  | nil => exact .nil
  | cons ht hs => exact .cons (Typed.subst ht h) (Supplied.subst hs h)
termination_by structural ts
end

def Signature.names (s : Signature) : List String :=
  let n := s.data.source.name
  [n, "ind-" ++ n, "rec-" ++ n, s.path, "compute-ind-" ++ n ++ "-" ++ s.path,
   "compute-rec-" ++ n ++ "-" ++ s.path] ++ s.data.points.map PointData.Point.name

variable {L : UniverseLimits} {env : PointData.Environment L}

structure Checked (env : PointData.Environment L) (s : Signature) : Prop where
  points : ∃ c, PointData.check L s.data [] = some c
  ordinary : s.data.indexed = false
  dimension : s.dimension = 1
  owner : s.carrier = s.data.source
  spine : s.params = List.range (s.data.parameters + s.maps.length)
  parameters : ∀ f ∈ s.maps, f.src < s.data.parameters ∧ f.tgt < s.data.parameters
  supported : ∀ p ∈ s.data.points, ∀ f ∈ p.fields, slot f ≠ .higher
  args : ∀ a ∈ s.fields, a.valid s.data.parameters = true
  unique : s.names.Nodup
  fresh : ∀ n ∈ s.names, n ≠ "" ∧ n ∉ env.names
  left : Typed s s.fields s.left .self
  right : Typed s s.fields s.right .self

def check (env : PointData.Environment L) (s : Signature) : Bool :=
  (PointData.check L s.data []).isSome &&
  !s.data.indexed && s.dimension == 1 && decide (s.carrier = s.data.source) &&
  s.params == List.range (s.data.parameters + s.maps.length) &&
  (s.maps.all fun f => decide (f.src < s.data.parameters ∧ f.tgt < s.data.parameters)) &&
  (s.data.points.all fun p => p.fields.all fun f => decide (slot f ≠ .higher)) &&
  s.fields.all (Slot.valid s.data.parameters) &&
  decide s.names.Nodup && (s.names.all fun n => !n.isEmpty && !(env.names.contains n)) &&
  decide (infer s s.fields s.left = some .self) &&
  decide (infer s s.fields s.right = some .self)

theorem check_sound (h : check env s = true) : Checked env s := by
  simp [check, Option.isSome_iff_exists, and_assoc] at h
  obtain ⟨p, i, d, o, r, m, f, a, u, n, l, b⟩ := h
  exact ⟨p, i, d, o, r, m, f, a, u, n, infer_sound l, infer_sound b⟩

theorem Checked.levels (h : Checked env s) : L.Allows .zero ∧ L.Allows (.succ .zero) := by
  obtain ⟨c, _⟩ := h.points
  exact ⟨c.small, c.classifier⟩

/-- An instance of the path retains *all* its arguments, so even a loop
whose endpoints mention no fields retains the parameter of its path. -/
structure Instance (s : Signature) (Δ : List Slot) where
  arg : Nat → Term
  typed : Substitution s Δ s.fields arg

def generic (s : Signature) : Instance s s.fields :=
  ⟨.var, fun _ _ hi => .var hi⟩

def Instance.left (i : Instance s Δ) := s.left.subst i.arg
def Instance.right (i : Instance s Δ) := s.right.subst i.arg

theorem endpoints (h : Checked env s) (i : Instance s Δ) :
    Typed s Δ i.left .self ∧ Typed s Δ i.right .self :=
  ⟨h.left.subst i.typed, h.right.subst i.typed⟩

mutual
theorem Term.comp (t : Term) (σ τ : Nat → Term) :
    (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) := by
  cases t with
  | var => rfl
  | app h as => simp only [Term.subst, Args.comp as σ τ]
termination_by structural t

theorem Args.comp (ts : Args) (σ τ : Nat → Term) :
    (ts.subst σ).subst τ = ts.subst (fun i => (σ i).subst τ) := by
  cases ts with
  | nil => rfl
  | cons u us => simp only [Args.subst, Term.comp u σ τ, Args.comp us σ τ]
termination_by structural ts
end

variable {Θ : List Slot} {τ : Nat → Term}

def Instance.pull (i : Instance s Δ) (u : Substitution s Θ Δ τ) : Instance s Θ :=
  ⟨fun n => (i.arg n).subst τ, fun n b hn => (i.typed n b hn).subst u⟩

/-! ## Images of endpoints

A variable of the carrier contributes its hypothesis. At a point call
we select the earlier point method and interleave each recursive field
with its recursively computed image. A parameter field contributes
only its value. The spine is checked independently of the generator.
-/

mutual
inductive Image where
  | ih (index : Nat)
  | method (point : Nat) (args : Spine)
  deriving DecidableEq, Repr
inductive Spine where
  | nil
  | plain (value : Term) (rest : Spine)
  | child (value : Term) (witness : Image) (rest : Spine)
  deriving DecidableEq, Repr
end

mutual
def imageOf (s : Signature) : Term → Image
  | .var i => .ih i
  | .app h as =>
    match h with
    | .point k =>
      .method k (augment s as (((lookup s (.point k)).getD ([], .higher)).1))
    | .map _ => .ih 0

def augment (s : Signature) : Args → List Slot → Spine
  | .cons v vs, .self :: bs => .child v (imageOf s v) (augment s vs bs)
  | .cons v vs, _ :: bs => .plain v (augment s vs bs)
  | _, _ => .nil
end

mutual
inductive HasImage (s : Signature) (Γ : List Slot) : Term → Image → Prop where
  | ih {i} : Γ[i]? = some .self → HasImage s Γ (.var i) (.ih i)
  | method {k as fs ws} :
      lookup s (.point k) = some (fs, .self) → WithIH s Γ as fs ws →
      HasImage s Γ (.app (.point k) as) (.method k ws)
inductive WithIH (s : Signature) (Γ : List Slot) : Args → List Slot → Spine → Prop where
  | nil : WithIH s Γ .nil [] .nil
  | plain {b t ts fs ws} : b ≠ .self → Typed s Γ t b → WithIH s Γ ts fs ws →
      WithIH s Γ (.cons t ts) (b :: fs) (.plain t ws)
  | child {t ts fs v ws} : HasImage s Γ t v → WithIH s Γ ts fs ws →
      WithIH s Γ (.cons t ts) (.self :: fs) (.child t v ws)
end

mutual
theorem image_typed {t : Term} (h : Typed s Γ t .self) : HasImage s Γ t (imageOf s t) := by
  cases h with
  | var hi => exact .ih hi
  | @app k as fs _ ok args =>
    cases k with
    | map i => simp [lookup] at ok
    | point i =>
      simp only [imageOf, ok, Option.getD]
      exact .method ok (augment_typed args)
termination_by structural t

theorem augment_typed {ts : Args} {fs : List Slot} (h : Supplied s Γ ts fs) :
    WithIH s Γ ts fs (augment s ts fs) := by
  cases h with
  | nil => exact .nil
  | @cons v vs a bs hv hs =>
    cases a with
    | self => exact .child (image_typed hv) (augment_typed hs)
    | param | higher => exact .plain (by simp) hv (augment_typed hs)
termination_by structural ts
end

mutual
def Image.subst (s : Signature) (τ : Nat → Term) : Image → Image
  | .ih i => imageOf s (τ i)
  | .method k as => .method k (as.subst s τ)
def Spine.subst (s : Signature) (τ : Nat → Term) : Spine → Spine
  | .nil => .nil
  | .plain v vs => .plain (v.subst τ) (vs.subst s τ)
  | .child v h vs => .child (v.subst τ) (h.subst s τ) (vs.subst s τ)
end

mutual
theorem image_subst {t : Term} (h : Typed s Γ t .self) (τ : Nat → Term) :
    (imageOf s t).subst s τ = imageOf s (t.subst τ) := by
  cases h with
  | var => rfl
  | @app k as fs _ ok args =>
    cases k with
    | map => simp [lookup] at ok
    | point => simp only [imageOf, ok, Option.getD, Term.subst, Image.subst, augment_subst args τ]
termination_by structural t

theorem augment_subst {ts : Args} {fs : List Slot} (h : Supplied s Γ ts fs) (τ : Nat → Term) :
    (augment s ts fs).subst s τ = augment s (ts.subst τ) fs := by
  cases h with
  | nil => rfl
  | @cons v vs a bs hv hs =>
    cases a with
    | self => simp only [augment, Spine.subst, Args.subst, image_subst hv τ, augment_subst hs τ]
    | param | higher => simp only [augment, Spine.subst, Args.subst, augment_subst hs τ]
termination_by structural ts
end

/-- The argument list follows the formal binder order (oldest first). -/
def variables : Nat → List Slot → Args
  | _, [] => .nil
  | k, _ :: bs => .cons (.var k) (variables (k+1) bs)

theorem variables_typed (k : Nat) (h : ∀ i b, fs[i]? = some b → Γ[k+i]? = some b) :
    Supplied s Γ (variables k fs) fs := by
  induction fs generalizing k with
  | nil => exact .nil
  | cons b bs ih =>
    refine .cons (.var (h 0 b rfl)) (ih _ ?_)
    intro i a ha
    rw [Nat.add_right_comm, Nat.add_assoc]
    exact h (i+1) a ha

def Instance.args (i : Instance s Δ) := (variables 0 s.fields).subst i.arg

theorem Instance.supplied (i : Instance s Δ) : Supplied s Δ i.args s.fields :=
  (variables_typed (s := s) (Γ := s.fields) (fs := s.fields) 0
    (fun _ _ e => by simpa using e)).subst i.typed

/-- An action in the computation equation always denotes path induction.
The opaque method is not a reduction rule for the action. -/
inductive Action where
  | ap
  | apd
  deriving DecidableEq, Repr

structure Call where
  name : String
  args : Args
  deriving DecidableEq, Repr

/-- The type of the method. In dependent mode the left image must be
transported along exactly this path before comparison at the right fiber.
The mode fixes the unique motive binder of the generated eliminator. -/
structure MethodType where
  mode : PointData.Mode
  level : Level
  start : Term
  finish : Term
  lhs : Image
  transport : Option Call
  rhs : Image
  deriving DecidableEq

structure Equation where
  name : String
  relation : MethodType
  action : Action
  path : Call
  branch : String
  supplied : Spine
  deriving DecidableEq

def Instance.call (i : Instance s Δ) : Call := ⟨s.path, i.args⟩

def method (i : Instance s Δ) (m : PointData.Mode) : MethodType :=
  ⟨m, .zero, i.left, i.right, imageOf s i.left,
    if m = .induction then some i.call else none, imageOf s i.right⟩

def computeName (s : Signature) (m : PointData.Mode) :=
  (if m = .induction then "compute-ind-" else "compute-rec-") ++ s.data.source.name ++ "-" ++ s.path

def equation (i : Instance s Δ) (m : PointData.Mode) : Equation :=
  ⟨computeName s m, method i m, if m = .induction then .apd else .ap, i.call, s.path,
    augment s i.args s.fields⟩

structure MethodTyped (i : Instance s Δ) (m : PointData.Mode) (t : MethodType) : Prop where
  mode : t.mode = m
  level : t.level = .zero
  start : t.start = i.left
  finish : t.finish = i.right
  left : HasImage s Δ i.left t.lhs
  right : HasImage s Δ i.right t.rhs
  over : t.transport = if m = .induction then some i.call else none

structure EquationTyped (i : Instance s Δ) (m : PointData.Mode) (e : Equation) : Prop where
  name : e.name = computeName s m
  relation : MethodTyped i m e.relation
  action : e.action = if m = .induction then .apd else .ap
  path : e.path = i.call
  branch : e.branch = s.path
  arguments : WithIH s Δ i.args s.fields e.supplied

theorem method_typed (h : Checked env s) (i : Instance s Δ) (m : PointData.Mode) :
    MethodTyped i m (method i m) :=
  ⟨rfl, rfl, rfl, rfl, image_typed (endpoints h i).1, image_typed (endpoints h i).2, rfl⟩

theorem equation_typed (h : Checked env s) (i : Instance s Δ) (m : PointData.Mode) :
    EquationTyped i m (equation i m) :=
  ⟨rfl, method_typed h i m, rfl, rfl, rfl, augment_typed i.supplied⟩

def Call.subst (τ : Nat → Term) (p : Call) : Call := {p with args := p.args.subst τ}

def MethodType.subst (s : Signature) (τ : Nat → Term) (t : MethodType) : MethodType :=
  { t with
    start := t.start.subst τ
    finish := t.finish.subst τ
    lhs := t.lhs.subst s τ
    transport := t.transport.map (Call.subst τ)
    rhs := t.rhs.subst s τ }

def Equation.subst (s : Signature) (τ : Nat → Term) (e : Equation) : Equation :=
  {e with relation := e.relation.subst s τ, path := e.path.subst τ, supplied := e.supplied.subst s τ}

theorem method_subst (h : Checked env s) (i : Instance s Δ) (u : Substitution s Θ Δ τ)
    (m : PointData.Mode) :
    (method i m).subst s τ = method (i.pull u) m := by
  have a := image_subst (endpoints h i).1 τ
  have b := image_subst (endpoints h i).2 τ
  simp only [method, MethodType.subst, a, b]
  cases m <;>
    simp [Instance.left, Instance.right, Instance.pull, Instance.call, Call.subst, Instance.args,
      Term.comp, Args.comp]

theorem equation_subst (h : Checked env s) (i : Instance s Δ) (u : Substitution s Θ Δ τ)
    (m : PointData.Mode) :
    (equation i m).subst s τ = equation (i.pull u) m := by
  simp only [equation, Equation.subst, method_subst h i u, augment_subst i.supplied]
  simp only [Instance.call, Call.subst, Instance.args, Args.comp, Instance.pull]

/-- Requests are normalized type ascriptions, not candidate implementations.
There is no judgmental computation entry for a path. -/
inductive Request where
  | eliminate (mode : PointData.Mode) (proposed : MethodType)
  | compute (mode : PointData.Mode) (proposed : Equation)
  | reducePath (mode : PointData.Mode)

def Request.matches (s : Signature) : Request → Bool
  | .eliminate m t => decide (t = method (generic s) m)
  | .compute m e => decide (e = equation (generic s) m)
  | .reducePath _ => false

def Request.key : Request → PointData.Mode × Bool
  | .eliminate m _ => (m, false)
  | .compute m _ | .reducePath m => (m, true)

def verify (env : PointData.Environment L) (s : Signature) (rs : List Request) : Bool :=
  check env s && decide (rs.map Request.key).Nodup && rs.all (Request.matches s)

def Request.Typed (s : Signature) : Request → Prop
  | .eliminate m t => MethodTyped (generic s) m t
  | .compute m e => EquationTyped (generic s) m e
  | .reducePath _ => False

theorem verify_sound {rs} (h : verify env s rs = true) :
    Checked env s ∧ (rs.map Request.key).Nodup ∧ ∀ r ∈ rs, r.Typed s := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have c := check_sound h.1.1
  refine ⟨c, h.1.2, ?_⟩
  intro r hr
  have e := h.2 r hr
  cases r with
  | eliminate m t =>
    have eq : t = method (generic s) m := of_decide_eq_true e
    subst t
    exact method_typed c _ _
  | compute m t =>
    have eq : t = equation (generic s) m := of_decide_eq_true e
    subst t
    exact equation_typed c _ _
  | reducePath => contradiction

/-! ## Realizing a generated equation in the shared identity rules

The signature pass above works before there is a carrier or an
eliminator in a model. For a proposed realization the following
translation fixes the path-induction motive and its base case. It
requires kernel typing of the specialized data, including the branch
after the endpoint computations, and derives the *type* of the opaque
computation law. It does not supply the law as a new kernel rule.
-/

namespace Kernel

/-- Interpret previously resolved heads and the fixed parameter spine.
The section already includes the motive and all methods. -/
structure Names where
  carrier : Expr
  motive : Expr
  sectionTerm : Expr
  variables : Nat → Expr
  operation : Head → Expr
  pointMethod : Nat → Expr
  pathHead : Expr
  pathMethod : Expr

mutual
def term (n : Names) : Term → Expr
  | .var k => n.variables k
  | .app h vs => applyArgs n (n.operation h) vs
def applyArgs (n : Names) (f : Expr) : Args → Expr
  | .nil => f
  | .cons v vs => applyArgs n (.app f (term n v)) vs
end

/- Specialized point-method images, after substituting the section
for the free recursive hypotheses of a path method. -/
mutual
def image (n : Names) : Image → Expr
  | .ih i => .app n.sectionTerm (n.variables i)
  | .method i ts => pointArgs n (n.pointMethod i) ts
def pointArgs (n : Names) (f : Expr) : Spine → Expr
  | .nil => f
  | .plain t ts => pointArgs n (.app f (term n t)) ts
  | .child t u ts => pointArgs n (.app (.app f (term n t)) (image n u)) ts
end

/-- In a computation clause the IH passed for each recursive field
is the whole section at that argument, in the original field order. -/
def applyMethod (n : Names) (f : Expr) : Spine → Expr
  | .nil => f
  | .plain t ts => applyMethod n (.app f (term n t)) ts
  | .child t _ ts =>
    applyMethod n (.app (.app f (term n t)) (.app n.sectionTerm (term n t))) ts

def up (e : Expr) := e.renameTerm (fun j => j + 2)

/-- The inner J has two new variables z and q, then a function binder.
In its codomain the de Bruijn index of z is two. -/
def move (X C x y p u : Expr) : Expr :=
  .app (.idElim X x
    (.pi (.app (up C) (up x)) (.app ((up C).renameTerm Nat.succ) (.var 2)))
    (.lam (.app C x) (.var 0)) y p) u

def motive (mode : Action) (X C f x : Expr) : Expr :=
  let start : Expr := .app (up f) (up x)
  let finish : Expr := .app (up f) (.var 1)
  match mode with
  | .ap => .id (up C) start finish
  | .apd => .id (.app (up C) (.var 1))
      (move (up X) (up C) (up x) (.var 1) (.var 0) start) finish

structure Inputs where
  X : Expr
  x : Expr
  y : Expr
  p : Expr
  C : Expr
  f : Expr
  action : Action
  witness : Expr
  leftImage : Expr
  rightImage : Expr

def realize (n : Names) (e : Equation) : Inputs :=
  ⟨n.carrier, term n e.relation.start, term n e.relation.finish,
    applyArgs n n.pathHead e.path.args, n.motive, n.sectionTerm, e.action,
    applyMethod n n.pathMethod e.supplied, image n e.relation.lhs, image n e.relation.rhs⟩

namespace Inputs

variable (b : Inputs)

def family := motive b.action b.X b.C b.f b.x
def base : Expr := .refl (.app b.f b.x)
def acted : Expr := .idElim b.X b.x b.family b.base b.y b.p
def atPath (Ξ : CubeCtx) := b.family.substTerm Ξ (TermSubst.forPath b.y b.p)
def branchType : Expr :=
  match b.action with
  | .ap => .id b.C b.leftImage b.rightImage
  | .apd => .id (.app b.C b.y) (move b.X b.C b.x b.y b.p b.leftImage) b.rightImage

def law (Ξ : CubeCtx) : Expr := .id (b.atPath Ξ) b.acted b.witness

/-- The actual path constructor, the J motive over an arbitrary
endpoint and path, reflexivity at the anchor and the instantiated path
method are premises. The point computation comparison must check in
this same kernel before we can use the branch at the J instance. No computation equality or type for ap/apd is
assumed. -/
structure Premises (L : UniverseLimits) (G : Context) : Prop where
  carrier : Derivable L (.isType G b.X .zero)
  start : Derivable L (.hasType G b.x b.X)
  finish : Derivable L (.hasType G b.y b.X)
  path : Derivable L (.hasType G b.p (.id b.X b.x b.y))
  motive : Derivable L (.isType (G.withPath b.X b.x) b.family .zero)
  refl : Derivable L (.hasType G b.base
    (b.family.substTerm G.cubes (TermSubst.forPath b.x (.refl b.x))))
  branch : Derivable L (.hasType G b.witness b.branchType)
  points : Derivable L (.typeEq G b.branchType (b.atPath G.cubes) .zero)
  domainScope : b.X.checkScope G.cubes G.types.length = true
  binderScope : (b.X.pathBinder b.x).checkScope G.cubes (G.types.length + 1) = true
  endScope : b.y.checkScope G.cubes G.types.length = true
  pathScope : b.p.checkScope G.cubes G.types.length = true

variable {G : Context}

theorem law_formed (h : b.Premises L G) : Derivable L (.isType G (b.law G.cubes) .zero) :=
  let binder := Derivable.idPathBinder h.carrier h.start h.domainScope
  .idForm (Derivable.idMotiveInstance binder h.binderScope h.motive h.finish h.path
    h.endScope h.pathScope)
    (.idElim h.carrier h.start binder h.motive h.refl h.finish h.path)
    (.transport h.branch h.points (by unfold atPath family; cases b.action <;> rfl))

theorem law_subst (h : b.Premises L G) {T ρ} (u : CheckedTermSubst L G T ρ) :
    Derivable L (.isType (G.retype T) ((b.law G.cubes).substTerm G.cubes ρ) .zero) :=
  (b.law_formed h).substTerm u

theorem law_cube (h : b.Premises L G) {D} (u : ShapeContextMap D G) :
    Derivable L (.isType D ((b.law G.cubes).substCube u.cubes) .zero) :=
  (b.law_formed h).reindexCube u

end Inputs

/-- Every accepted computation request has the exact generated spine.
Once the specialized premises check, its proposed equation is a type
in the same kernel and at the same level. -/
theorem generated {rs m e} (ok : verify env s rs = true) (mem : Request.compute m e ∈ rs)
    (n : Names) {G} (h : (realize n e).Premises L G) :
    EquationTyped (generic s) m e ∧
    Derivable L (.isType G ((realize n e).law G.cubes) .zero) :=
  ⟨(verify_sound ok).2.2 _ mem, Inputs.law_formed _ h⟩

end Kernel

end RzkCore.PathData
