import RzkCore.Inductive
import RzkCore.Restriction

/-!
# Realization of one externally guarded cube

The ordinary point-only schema of Rzk 0.11.4, data.rzk.md §Shape fields,
has a single nonrecursive field in a different layer from a type parameter.
Keep the cube and predicate external. The ordinary carrier below is the
free one-constructor family on the well-typed arguments in each context.
A family presented over its generic point is an ordinary type in the
guarded context. The translation of point computation uses shape beta.
-/

namespace RzkCore.RealizedShape

variable {L : UniverseLimits} {Γ : Context} {J : Cube} {φ : Tope}

/-- Formation at level zero. The generic point enters the *cube* context.
The classifier of the small motive lives one level higher. -/
structure Formation (L : UniverseLimits) (Γ : Context) (J : Cube) (φ : Tope) : Prop where
  context : CheckedContext L Γ
  scope : φ.checkScope (J :: Γ.cubes) = true
  small : L.Allows .zero
  classifier : L.Allows (.succ .zero)

def check (L : UniverseLimits) (Γ : Context) (J : Cube) (φ : Tope) : Bool :=
  decide (1 < L.height) && φ.checkScope (J :: Γ.cubes)

theorem formation (ctx : CheckedContext L Γ) (ok : check L Γ J φ = true) :
    Formation L Γ J φ := by
  obtain ⟨size, scope⟩ := Bool.and_eq_true_iff.mp ok
  have h : 1 < L.height := of_decide_eq_true size
  exact ⟨ctx, scope, ⟨trivial, Nat.lt_trans (by decide : 0 < 1) h⟩, ⟨trivial, h⟩⟩

/-- Reserve the fixed family and point names against all earlier
declarations, including the generated names of other ordinary data. -/
def names := PointData.generatedNames "Shape" ["point"]

def checkDeclaration (env : PointData.Environment L) (Γ : Context) (J : Cube) (φ : Tope) : Bool :=
  check L Γ J φ && names.all fun n => !(env.names.contains n)

theorem declaration {env : PointData.Environment L} (ctx : CheckedContext L Γ)
    (ok : checkDeclaration env Γ J φ = true) :
    Formation L Γ J φ ∧ names.Nodup ∧ ∀ n ∈ names, n ∉ env.names := by
  obtain ⟨h, fresh⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨formation ctx h, by decide, by simpa using fresh⟩

/-- The shape field may depend on ambient cube variables. -/
structure Field (Γ : Context) (J : Cube) (φ : Tope) where
  term : CubeTerm
  sorted : CubeTyping Γ.cubes term J
  guard : TopeEntails Γ.cubes Γ.topes (φ.subst (CubeSubst.single sorted))

def checkField (Γ : Context) (J : Cube) (φ : Tope) (u : CubeTerm) (c : TopeCert) : Bool :=
  if h : checkCubeTyping Γ.cubes u J = true then
    verifyTopeCert Γ.cubes Γ.topes c (φ.subst (CubeSubst.single (checkCubeTyping_sound h)))
  else false

def fieldOfCheck {u c} (h : checkField Γ J φ u c = true) : Field Γ J φ :=
  have hs : checkCubeTyping Γ.cubes u J = true := by
    unfold checkField at h
    split at h <;> first | assumption | contradiction
  ⟨u, checkCubeTyping_sound hs, verifyTopeCert_sound (c := c) (by
    unfold checkField at h
    split at h <;> first | exact h | contradiction)⟩

/-- The fixed generated ordinary entries. No ordinary type represents
CUBE or TOPE. An element of the realized type is a fresh constructor. -/
inductive Shape (s : Formation L Γ J φ) : Type where
  | point (arg : Field Γ J φ)

variable {s : Formation L Γ J φ}

def induction (C : Shape s → Type) (d : ∀ t, C (.point t)) : ∀ x, C x
  | .point t => d t

def recursion (C : Type) (d : Field Γ J φ → C) : Shape s → C :=
  induction (fun _ => C) d

theorem ind_point (C : Shape s → Type) (d : ∀ t, C (.point t)) (t : Field Γ J φ) :
    induction C d (.point t) = d t := rfl

theorem rec_point (C : Type) (d : Field Γ J φ → C) (t : Field Γ J φ) :
    recursion (s := s) C d (.point t) = d t := rfl

/-- Signature of a specialized method B(point i), m(i) in the free
presentation. The type and term are checked under exactly the same
guard. No inhabitant is required off that guard. -/
structure Method (s : Formation L Γ J φ) where
  family : Expr
  body : Expr
  formed : Derivable L (.isType (Γ.withCubeGuard J φ) family .zero)
  typed : Derivable L (.hasType (Γ.withCubeGuard J φ) body family)

namespace Method

variable (m : Method s)

theorem domain : Derivable L (.isType Γ (.shapePi J φ m.family) .zero) :=
  .shapeForm s.context m.formed

theorem sectionTyping :
    Derivable L (.hasType Γ (.shapeLam J φ m.body) (.shapePi J φ m.family)) :=
  .shapeLam s.context m.formed m.typed

def motive : Shape s → Expr :=
  recursion Expr fun t => m.family.substCube (CubeSubst.single t.sorted)

def apply : Shape s → Expr :=
  recursion Expr fun t => .shapeApp (.shapeLam J φ m.body) t.term

def result : Shape s → Expr :=
  recursion Expr fun t => m.body.substCube (CubeSubst.single t.sorted)

theorem motive_formed (x : Shape s) : Derivable L (.isType Γ (m.motive x) .zero) := by
  cases x with
  | point t =>
    exact m.formed.reindexCube (ShapeContextMap.instantiate t.sorted s.context.topeScope t.guard)

theorem apply_typed (x : Shape s) : Derivable L (.hasType Γ (m.apply x) (m.motive x)) := by
  cases x with
  | point t => exact .shapeApp t.sorted m.sectionTyping t.guard

theorem result_typed (x : Shape s) : Derivable L (.hasType Γ (m.result x) (m.motive x)) := by
  cases x with
  | point t => exact Derivable.shapeBetaRhs s.context t.sorted m.typed t.guard

theorem beta (x : Shape s) :
    Derivable L (.convTerm Γ (m.apply x) (m.result x) (m.motive x)) := by
  cases x with
  | point t => exact .shapeBeta t.sorted s.context m.formed m.typed t.guard

/-- Nondependent rec-Shape requires the *same ambient C* at each point. -/
structure Constant (C : Expr) : Prop where
  ambient : Derivable L (.isType Γ C .zero)
  weakened : m.family = C.substCube (CubeSubst.weaken J Γ.cubes)

theorem constant_motive {C} (h : m.Constant C) (x : Shape s) : m.motive x = C := by
  cases x with
  | point t =>
    change m.family.substCube (CubeSubst.single t.sorted) = C
    rw [h.weakened, ← Expr.substCube_comp, CubeSubst.single_weaken, Expr.substCube_id]

theorem rec_beta {C} (h : m.Constant C) (x : Shape s) :
    Derivable L (.convTerm Γ (m.apply x) (m.result x) C) :=
  m.constant_motive h x ▸ m.beta x

end Method

section BaseChange
variable {Δ : Context} (f : ShapeContextMap Δ Γ)

theorem Formation.pull (s : Formation L Γ J φ) :
    Formation L Δ J (φ.subst (f.cubes.lift J)) :=
  ⟨s.context.reindexCube f, φ.checkScope_subst _ s.scope, s.small, s.classifier⟩

def Field.pull (t : Field Γ J φ) : Field Δ J (φ.subst (f.cubes.lift J)) where
  term := t.term.subst f.cubes
  sorted := t.sorted.subst f.cubes
  guard := by
    have e := f.mapEntails t.guard
    rw [← Tope.subst_comp, CubeSubst.comp_single, Tope.subst_comp] at e
    exact e

def Shape.pull : Shape s → Shape (s.pull f)
  | .point t => .point (t.pull f)

def Method.pull (m : Method s) : Method (s.pull f) where
  family := m.family.substCube (f.cubes.lift J)
  body := m.body.substCube (f.cubes.lift J)
  formed := m.formed.reindexCube (f.withGuard J φ s.scope)
  typed := m.typed.reindexCube (f.withGuard J φ s.scope)

theorem Method.Constant.pull {m : Method s} {C : Expr} (h : m.Constant C) :
    (m.pull f).Constant (C.substCube f.cubes) := by
  refine ⟨h.ambient.reindexCube f, ?_⟩
  change m.family.substCube (f.cubes.lift J) = _
  rw [h.weakened, ← Expr.substCube_comp, CubeSubst.lift_weaken, Expr.substCube_comp]

private theorem field_inst (t : Field Γ J φ) (e : Expr) :
    (e.substCube (f.cubes.lift J)).substCube (CubeSubst.single (t.pull f).sorted) =
      (e.substCube (CubeSubst.single t.sorted)).substCube f.cubes := by
  rw [← Expr.substCube_comp, ← Expr.substCube_comp, CubeSubst.comp_single]
  rfl

/-- Both sides of beta, as well as the dependent type, commute with
cube substitutions and tope refinements. -/
theorem Method.pull_commutes (m : Method s) (x : Shape s) :
    (m.pull f).apply (x.pull f) = (m.apply x).substCube f.cubes ∧
    (m.pull f).result (x.pull f) = (m.result x).substCube f.cubes ∧
    (m.pull f).motive (x.pull f) = (m.motive x).substCube f.cubes := by
  cases x with
  | point t => exact ⟨rfl, field_inst f t m.body, field_inst f t m.family⟩

end BaseChange

section Ordinary
variable {Δ : TyCtx} {τ : TermSubst} (u : CheckedTermSubst L Γ Δ τ)

include u in
theorem Formation.retype (s : Formation L Γ J φ) : Formation L (Γ.retype Δ) J φ :=
  ⟨u.target, s.scope, s.small, s.classifier⟩

def Shape.retype : Shape s → Shape (s.retype u)
  | .point t => .point ⟨t.term, t.sorted, t.guard⟩

def Method.retype (m : Method s) : Method (s.retype u) where
  family := m.family.substTerm (J :: Γ.cubes) (τ.reindexCube (CubeSubst.weaken J Γ.cubes))
  body := m.body.substTerm (J :: Γ.cubes) (τ.reindexCube (CubeSubst.weaken J Γ.cubes))
  formed := m.formed.substTerm (u.liftCube s.scope)
  typed := m.typed.substTerm (u.liftCube s.scope)

private theorem subst_inst (τ : TermSubst) (t : Field Γ J φ) (e : Expr) :
    (e.substTerm (J :: Γ.cubes) (τ.reindexCube (CubeSubst.weaken J Γ.cubes))).substCube
      (CubeSubst.single t.sorted) =
    (e.substCube (CubeSubst.single t.sorted)).substTerm Γ.cubes τ := by
  rw [Expr.substTerm_substCube]
  congr 1
  funext i
  simp only [TermSubst.reindexCube, ← Expr.substCube_comp, CubeSubst.single_weaken,
    Expr.substCube_id]

theorem Method.Constant.retype {m : Method s} {C : Expr} (h : m.Constant C) :
    (m.retype u).Constant (C.substTerm Γ.cubes τ) := by
  refine ⟨h.ambient.substTerm u, ?_⟩
  simp only [Method.retype, h.weakened]
  exact (Expr.substTerm_substCube C τ (CubeSubst.weaken J Γ.cubes)).symm

theorem Method.retype_commutes (m : Method s) (x : Shape s) :
    (m.retype u).apply (x.retype u) = (m.apply x).substTerm Γ.cubes τ ∧
    (m.retype u).result (x.retype u) = (m.result x).substTerm Γ.cubes τ ∧
    (m.retype u).motive (x.retype u) = (m.motive x).substTerm Γ.cubes τ := by
  cases x with
  | point t => exact ⟨rfl, subst_inst τ t m.body, subst_inst τ t m.family⟩

end Ordinary

/-- On any ambient face the computed branch gives a typed boundary.
The whole elimination can therefore be used at this restriction. -/
theorem Method.onFace (m : Method s) (x : Shape s) {ψ : Tope}
    (h : ψ.checkScope Γ.cubes = true) :
    Derivable L (.hasType Γ (m.apply x) (.restrict (m.motive x) ψ (m.result x))) :=
  .restrictIntro (.restrictForm (m.motive_formed x) ((m.result_typed x).assumeFace h))
    (m.apply_typed x) ((m.beta x).assumeFace h)

theorem Method.boundary (m : Method s) (x : Shape s) {ψ : Tope}
    (h : ψ.checkScope Γ.cubes = true) (e : TopeEntails Γ.cubes Γ.topes ψ) :
    Derivable L (.convTerm Γ
      (.coerce (.lam (.restrict (m.motive x) ψ (m.result x)) (.var 0))
        (m.motive x) (m.apply x)) (m.result x) (m.motive x)) :=
  .restrictBoundary (m.motive_formed x) ((m.result_typed x).assumeFace h) (m.onFace x h) e

/-! ## Specialized guarded point methods

A method returning a point of a second realization must discharge that
second guard under the original binder. The two guards need not agree.
The generated role is rec-Shape with an ordinary constant codomain.
-/

variable {K : Cube} {ψ : Tope} {r : Formation L Γ K ψ}

structure PointMethod (_s : Formation L Γ J φ) (_r : Formation L Γ K ψ) where
  arg : Field (Γ.withCubeGuard J φ) K (ψ.subst ((CubeSubst.weaken J Γ.cubes).lift K))

def checkPointMethod (_s : Formation L Γ J φ) (_r : Formation L Γ K ψ)
    (u : CubeTerm) (c : TopeCert) : Bool :=
  checkField (Γ.withCubeGuard J φ) K (ψ.subst ((CubeSubst.weaken J Γ.cubes).lift K)) u c

def pointMethodOfCheck {u c} (h : checkPointMethod s r u c = true) : PointMethod s r :=
  ⟨fieldOfCheck h⟩

def instantiatePoint (d : PointMethod s r) (t : Field Γ J φ) : Field Γ K ψ where
  term := d.arg.term.subst (CubeSubst.single t.sorted)
  sorted := d.arg.sorted.subst (CubeSubst.single t.sorted)
  guard := by
    let f := ShapeContextMap.instantiate t.sorted s.context.topeScope t.guard
    have g := (d.arg.pull f).guard
    change TopeEntails Γ.cubes Γ.topes
      (((ψ.subst ((CubeSubst.weaken J Γ.cubes).lift K)).subst
        ((CubeSubst.single t.sorted).lift K)).subst
          (CubeSubst.single (d.arg.sorted.subst (CubeSubst.single t.sorted)))) at g
    rw [← Tope.subst_comp _ _ ψ, ← CubeSubst.lift_comp, CubeSubst.single_weaken,
      CubeSubst.lift_id, Tope.subst_id] at g
    exact g

def mapPoints (d : PointMethod s r) : Shape s → Shape r :=
  recursion (Shape r) fun t => .point (instantiatePoint d t)

theorem map_point (d : PointMethod s r) (t : Field Γ J φ) :
    mapPoints d (.point t) = .point (instantiatePoint d t) := rfl

section PointReindex
variable {Δ : Context} (f : ShapeContextMap Δ Γ)

def PointMethod.pull (d : PointMethod s r) : PointMethod (s.pull f) (r.pull f) := by
  refine ⟨⟨d.arg.term.subst (f.cubes.lift J), d.arg.sorted.subst (f.cubes.lift J), ?_⟩⟩
  have a := (d.arg.pull (f.withGuard J φ s.scope)).guard
  change TopeEntails _ _
    (((ψ.subst ((CubeSubst.weaken J Γ.cubes).lift K)).subst ((f.cubes.lift J).lift K)).subst
      (CubeSubst.single (d.arg.sorted.subst (f.cubes.lift J)))) at a
  rw [← Tope.subst_comp _ _ ψ, ← CubeSubst.lift_comp, CubeSubst.lift_weaken, CubeSubst.lift_comp,
    Tope.subst_comp] at a
  exact a

private theorem field_ext {t u : Field Γ J φ} (e : t.term = u.term) : t = u := by
  cases t
  cases u
  cases e
  rfl

theorem map_pull (d : PointMethod s r) (x : Shape s) :
    mapPoints (d.pull f) (x.pull f) = (mapPoints d x).pull f := by
  cases x with
  | point t =>
    apply congrArg Shape.point
    apply field_ext
    change ((d.pull f).arg.term.subst (CubeSubst.single (t.pull f).sorted)) =
      (d.arg.term.subst (CubeSubst.single t.sorted)).subst f.cubes
    have he : (d.pull f).arg.term = d.arg.term.subst (f.cubes.lift J) := rfl
    rw [he, ← CubeTerm.subst_comp, ← CubeTerm.subst_comp, CubeSubst.comp_single]
    rfl

end PointReindex

def PointMethod.retype {Δ τ} (u : CheckedTermSubst L Γ Δ τ) (d : PointMethod s r) :
    PointMethod (s.retype u) (r.retype u) :=
  ⟨⟨d.arg.term, d.arg.sorted, d.arg.guard⟩⟩

theorem map_retype {Δ τ} (u : CheckedTermSubst L Γ Δ τ) (d : PointMethod s r) (x : Shape s) :
    mapPoints (d.retype u) (x.retype u) = (mapPoints d x).retype u := by
  cases x
  rfl

end RzkCore.RealizedShape
