import RzkCore.PathConstructors
import RzkCore.ConversionCertificate

/-!
# Form a specialized path computation type by ordinary replay

The normalized request fixes the method images and whether the action
is ap or apd. The supplied expressions interpret the resolved heads in
one ordinary context. The resulting law is a type, without a constant
inhabiting it or a new definitional equality. See PathConstructors for
the one-path fragment of Rzk 0.11.4.
-/

namespace RzkCore.FullVerify

open PathData

/-- A finite interpretation of a resolved path equation. Slot numbers
are those of PathData, before translation to ordinary expressions. -/
structure PathStep where
  signature : PathData.Signature
  mode : PointData.Mode
  proposed : Equation
  carrier : Expr
  motive : Expr
  sectionTerm : Expr
  variables : List Expr
  maps : List Expr
  points : List Expr
  methods : List Expr
  path : Expr
  branch : Expr

namespace PathStep

variable (q : PathStep)

/-- Only used slots contribute to the specialized judgment. The checker
also requires exact table lengths, even for unused slots. -/
def namesWith (outside : Expr) : Kernel.Names :=
  ⟨q.carrier, q.motive, q.sectionTerm, fun i => q.variables[i]?.getD outside,
    fun h => match h with
      | .map i => q.maps[i]?.getD outside
      | .point i => q.points[i]?.getD outside,
    fun i => q.methods[i]?.getD outside, q.path, q.branch⟩

def names := q.namesWith .recBot

def inputs := Kernel.realize q.names q.proposed

def goal (G : Context) := Judgment.isType G (q.inputs.law G.cubes) .zero

/-- The last premise compares the point-method images with the two
section applications. Tree replay charges it to conversion. -/
def obligations (G : Context) : List Judgment :=
  let b := q.inputs
  [.isType G b.X .zero, .hasType G b.x b.X, .hasType G b.y b.X,
   .hasType G b.p (.id b.X b.x b.y), .isType (G.withPath b.X b.x) b.family .zero,
   .hasType G b.base (b.family.substTerm G.cubes (TermSubst.forPath b.x (.refl b.x))),
   .hasType G b.witness b.branchType, .typeEq G b.branchType (b.atPath G.cubes) .zero]

def tables : Bool :=
  q.variables.length == q.signature.fields.length &&
  q.maps.length == q.signature.maps.length &&
  q.points.length == q.signature.data.points.length &&
  q.methods.length == q.signature.data.points.length

def scopes (G : Context) : Bool :=
  let b := q.inputs
  b.X.checkScope G.cubes G.types.length &&
  (b.X.pathBinder b.x).checkScope G.cubes (G.types.length + 1) &&
  b.y.checkScope G.cubes G.types.length &&
  b.p.checkScope G.cubes G.types.length

/-- A local path signature is fresh for the ordinary prefix. Formation
does not install any of its names into that prefix. -/
structure Ready (L : UniverseLimits) (prior : List CheckedDeclaration) (G : Context) : Prop where
  declaration : PathData.Checked (L := L) ⟨prior, []⟩ q.signature
  equation : EquationTyped (generic q.signature) q.mode q.proposed
  layout : q.tables = true
  scope : q.scopes G = true

variable {L : UniverseLimits} {prior : List CheckedDeclaration} {G : Context}

def prepare (L : UniverseLimits) (prior : List CheckedDeclaration) (G : Context) :
    Option (PLift (q.Ready L prior G)) :=
  if ok : PathData.verify (L := L) ⟨prior, []⟩ q.signature [.compute q.mode q.proposed] then
    if h : q.tables ∧ q.scopes G then
      some ⟨⟨(PathData.verify_sound ok).1, (PathData.verify_sound ok).2.2 _ (.head _), h.1, h.2⟩⟩
    else none
  else none

theorem derive (r : q.Ready L prior G)
    (kids : ConversionPlan.Premises L (q.obligations G)) :
    EquationTyped (generic q.signature) q.mode q.proposed ∧ Derivable L (q.goal G) := by
  have sc := r.scope
  simp only [scopes, Bool.and_eq_true] at sc
  change _ ∧ Derivable L (.isType G (q.inputs.law G.cubes) .zero)
  refine ⟨r.equation, Kernel.Inputs.law_formed q.inputs ?_⟩
  simp only [obligations, ConversionPlan.Premises] at kids
  obtain ⟨a,b,c,d,e,f,g,h,_⟩ := kids
  exact ⟨a,b,c,d,e,f,g,h,sc.1.1.1,sc.1.1.2,sc.1.2,sc.2⟩

/- The finite slot tables are extended to total functions for Kernel.realize.
Changing the extension outside their domain has no effect. -/
private theorem slot_eq {xs : List Expr} {ys : List α} {i : Nat}
    (len : xs.length = ys.length) (bound : i < ys.length) (a b : Expr) :
    xs[i]?.getD a = xs[i]?.getD b := by
  rw [List.getElem?_eq_getElem (len.symm ▸ bound : i < xs.length)]
  rfl

variable {q} (layout : q.tables = true) (a b : Expr)

include layout in
private theorem var_eq {i k} (ok : q.signature.fields[i]? = some k) :
    (q.namesWith a).variables i = (q.namesWith b).variables i := by
  simp only [tables, Bool.and_eq_true, beq_iff_eq] at layout
  exact slot_eq layout.1.1.1 (List.getElem?_eq_some_iff.mp ok).choose a b

include layout in
private theorem op_eq {h fs k} (ok : lookup q.signature h = some (fs, k)) :
    (q.namesWith a).operation h = (q.namesWith b).operation h := by
  simp only [tables, Bool.and_eq_true, beq_iff_eq] at layout
  cases h <;> simp only [lookup, Option.map_eq_some_iff] at ok
  · obtain ⟨_,e,_⟩ := ok
    exact slot_eq layout.1.1.2 (List.getElem?_eq_some_iff.mp e).choose a b
  · obtain ⟨_,e,_⟩ := ok
    exact slot_eq layout.1.2 (List.getElem?_eq_some_iff.mp e).choose a b

open Kernel

mutual
private theorem term_eq (layout : q.tables = true) (a b : Expr) {t k}
    (ok : Typed q.signature q.signature.fields t k) :
    term (q.namesWith a) t = term (q.namesWith b) t := by
  cases ok with
  | var h => exact var_eq layout a b h
  | app h args =>
    rw [term, term, op_eq layout a b h]
    exact args_eq layout a b args _
termination_by structural t

private theorem args_eq (layout : q.tables = true) (a b : Expr) {ts fs}
    (ok : Supplied q.signature q.signature.fields ts fs) (f : Expr) :
    applyArgs (q.namesWith a) f ts = applyArgs (q.namesWith b) f ts := by
  cases ok with
  | nil => rfl
  | cons h rest =>
    rw [applyArgs, applyArgs, term_eq layout a b h]
    exact args_eq layout a b rest _
termination_by structural ts
end

include layout
mutual
private theorem image_eq {t v} (ty : Typed q.signature q.signature.fields t .self)
    (ok : HasImage q.signature q.signature.fields t v) :
    image (q.namesWith a) v = image (q.namesWith b) v := by
  cases ok with
  | ih h =>
    rw [image, image, var_eq layout a b h]
    rfl
  | @method k ts fs ws h sp =>
    have key : (q.namesWith a).pointMethod k = (q.namesWith b).pointMethod k := by
      simp only [tables, Bool.and_eq_true, beq_iff_eq] at layout
      obtain ⟨_,e,_⟩ := Option.map_eq_some_iff.mp h
      exact slot_eq layout.2 (List.getElem?_eq_some_iff.mp e).choose a b
    cases ty with
    | app h' args =>
      cases Option.some.inj (h.symm.trans h')
      rw [image, image, key]
      exact spine_eq args sp _
termination_by structural v

private theorem spine_eq {ts fs ws} (ty : Supplied q.signature q.signature.fields ts fs)
    (ok : WithIH q.signature q.signature.fields ts fs ws) (f : Expr) :
    pointArgs (q.namesWith a) f ws = pointArgs (q.namesWith b) f ws := by
  cases ok with
  | nil => rfl
  | plain _ h rest =>
    cases ty with
    | cons _ next =>
      rw [pointArgs, pointArgs, term_eq layout a b h]
      exact spine_eq next rest _
  | child h rest =>
    cases ty with
    | cons t next =>
      rw [pointArgs, pointArgs, term_eq layout a b t, image_eq t h]
      exact spine_eq next rest _
termination_by structural ws
end

private theorem method_eq {ts fs ws} (ty : Supplied q.signature q.signature.fields ts fs)
    (ok : WithIH q.signature q.signature.fields ts fs ws) (f : Expr) :
    applyMethod (q.namesWith a) f ws = applyMethod (q.namesWith b) f ws := by
  cases ok with
  | nil => rfl
  | plain _ _ rest | child _ rest =>
    cases ty with
    | cons t next =>
      rw [applyMethod, applyMethod, term_eq layout a b t]
      exact method_eq next rest _
termination_by structural ws

omit layout in
theorem Ready.independent (r : q.Ready L prior G) :
    realize (q.namesWith a) q.proposed = realize (q.namesWith b) q.proposed := by
  have e := r.equation
  have pair := endpoints r.declaration (generic q.signature)
  unfold realize
  rw [e.relation.start, e.relation.finish, e.path,
    term_eq r.layout a b pair.1, term_eq r.layout a b pair.2,
    image_eq r.layout a b pair.1 e.relation.left, image_eq r.layout a b pair.2 e.relation.right]
  change Inputs.mk _ _ _ (applyArgs _ q.path (generic q.signature).args) _ _ _
      (applyMethod _ q.branch _) _ _ =
    Inputs.mk _ _ _ (applyArgs _ q.path (generic q.signature).args) _ _ _
      (applyMethod _ q.branch _) _ _
  rw [args_eq r.layout a b (generic q.signature).supplied,
    method_eq r.layout a b (generic q.signature).supplied e.arguments]
  rfl

end PathStep
end RzkCore.FullVerify
