import RzkCore.BoundaryReplay

/-!
# Ordinary recOR against a finite system of prescriptions

Check each original branch and its overlaps at the underlying type.
Under each branch guard, a prescription either meets the context
and requires a local equation, or has a checked empty intersection.
These decisions are relative to the original site. No prescription
is erased from the resulting type.
-/

namespace RzkCore.FullVerify

inductive FaceCell where
  | keep (admission : Admission)
  | prune (empty : TopeCert)

namespace FaceCell

variable {L : UniverseLimits} {Γ : Context} {A : Expr}

def Meets (L : UniverseLimits) (Γ : Context) (A : Expr) (a c : FaceArm) : Prop :=
  let Δ := (Γ.withFace a.face).withFace c.face
  Derivable L (.termEq Δ a.value c.value A) ∨ TopeEntails Δ.cubes Δ.topes .bot

structure Evidence (L : UniverseLimits) (P : Prop) where
  premises : List Judgment
  derive : ConversionPlan.Premises L premises → P

def check (L : UniverseLimits) (Γ : Context) (A : Expr) (a c : FaceArm)
    (cell : FaceCell) : Option (Evidence L (Meets L Γ A a c)) := do
  let Δ := (Γ.withFace a.face).withFace c.face
  match cell with
  | .keep w =>
    let _ ← Admission.check (Γ.withFace a.face) [c.face] w
    return ⟨[.termEq Δ a.value c.value A], fun p => .inl p.1⟩
  | .prune cert =>
    if h : verifyTopeCert Δ.cubes Δ.topes cert .bot then
      return ⟨[], fun _ => .inr (verifyTopeCert_sound h)⟩
    else none

/-- Traverse in source order, requiring exactly one entry per occurrence. -/
def collect {α β : Type} (L : UniverseLimits) (P : α → Prop)
    (f : (a : α) → β → Option (Evidence L (P a))) :
    (xs : List α) → List β → Option (Evidence L (∀ x ∈ xs, P x))
  | [], [] => some ⟨[], fun _ => by simp⟩
  | a :: xs, c :: cs => do
    let head ← f a c
    let rest ← collect L P f xs cs
    return ⟨head.premises ++ rest.premises, fun p => by
      obtain ⟨left, right⟩ := ConversionPlan.Premises.separate head.premises rest.premises p
      intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact head.derive left
      · exact rest.derive right x later⟩
  | _, _ => none

def grid (L : UniverseLimits) (Γ : Context) (A : Expr) (b r : Faces) :=
  collect L (fun a => ∀ c ∈ r.arms, Meets L Γ A a c)
    (fun a => collect L (Meets L Γ A a) (check L Γ A a) r.arms) b.arms

end FaceCell

namespace Faces.System

variable {L : UniverseLimits} {Γ : Context} {A : Expr} {l : Level} {b r : Faces}

theorem branch (s : System L Γ A l b) {a : FaceArm} (m : a ∈ b.arms) :
    Derivable L (.hasType (Γ.withFace a.face) a.value A) := by
  have h : Γ.topes.all (Tope.checkScope Γ.cubes) := s.formed.checkedContext.topeScope
  have active : TopeEntails Γ.cubes (a.face :: Γ.topes) a.face := .assume (.head _)
  have localResult := derive s.formed s.scope s.branches (Ψ := a.face :: Γ.topes)
    (by simp only [List.all_cons, faceScope (Γ := Γ) m s.scope, h, Bool.and_self])
    (fun _ ha => .tail _ ha) (covers (Γ := Γ) m active)
  exact (localResult.computes a m active).termEqTyped.2

theorem overlap (s : System L Γ A l b) (t : System L Γ A l r)
    {a c : FaceArm} (ma : a ∈ b.arms) (mc : c ∈ r.arms)
    (cell : FaceCell.Meets L Γ A a c) :
    Derivable L (.termEq ((Γ.withFace a.face).withFace c.face) a.value c.value A) := by
  rcases cell with eq | empty
  · exact eq
  have left := (s.branch ma).assumeFace (faceScope (Γ := Γ) mc t.scope)
  have right : Derivable L (.hasType ((Γ.withFace a.face).withFace c.face) c.value A) :=
    (t.branch mc).refineTopes (Ψ := c.face :: a.face :: Γ.topes) left.checkedContext.topeScope
      (by
        intro φ h
        exact .assume (List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _)) h))
  exact .termEqStep left right (.termEqOfBot left right empty)

/-- Only the union of the target prescriptions needs to be covered
when comparing two restrictions. No original branch is introduced. -/
theorem compareBoundary (s : System L Γ A l b) (t : System L Γ A l r)
    (covered : TopeEntails Γ.cubes (r.cover :: Γ.topes) b.cover)
    (grid : ∀ a ∈ b.arms, ∀ c ∈ r.arms, FaceCell.Meets L Γ A a c) :
    Derivable L (.termEq (Γ.withFace r.cover) b.term r.term A) := by
  have h : Γ.topes.all (Tope.checkScope Γ.cubes) := s.formed.checkedContext.topeScope
  have typed := (derive s.formed s.scope s.branches (Ψ := r.cover :: Γ.topes)
    (by simp only [List.all_cons, t.scope, h, Bool.and_self]) (fun _ m => .tail _ m) covered).typed
  apply glue (Γ := Γ.withFace r.cover) (b := b) s.scope covered typed t.onUnion.typed
  intro a ma
  have eq := compareOnUnion (Ψ := a.face :: Γ.topes) t.formed t.scope t.branches
    (fun _ m => .tail _ m) (s.branch ma)
    (fun _ mc => s.overlap t ma mc (grid a ma _ mc))
  let Ψ := a.face :: r.cover :: Γ.topes
  have sorted : Ψ.all (Tope.checkScope Γ.cubes) := by
    simp only [Ψ, List.all_cons, faceScope (Γ := Γ) ma s.scope, t.scope, h, Bool.and_self]
  have active : TopeEntails Γ.cubes Ψ a.face := .assume (.head _)
  have res := derive s.formed s.scope s.branches sorted (fun _ m => .tail _ (.tail _ m))
    (covers (Γ := Γ) ma active)
  refine .termTrans (res.computes a ma active) (eq.refineTopes sorted ?_)
  intro φ m
  apply TopeEntails.assume
  exact (List.mem_cons.mp m).elim (fun e => .tail _ (e ▸ .head _))
    (fun mem => (List.mem_cons.mp mem).elim (fun e => e ▸ .head _) (fun h => .tail _ (.tail _ h)))

theorem restricted (s : System L Γ A l b) (t : System L Γ A l r)
    (coverage : TopeEntails Γ.cubes Γ.topes b.cover)
    (grid : ∀ a ∈ b.arms, ∀ c ∈ r.arms, FaceCell.Meets L Γ A a c) :
    Derivable L (.hasType Γ b.term (r.restriction A)) := by
  have h : Γ.topes.all (Tope.checkScope Γ.cubes) := s.formed.checkedContext.topeScope
  have typed := (derive s.formed s.scope s.branches h (List.Subset.refl _) coverage).typed
  exact (t.introduce typed
    (s.compareBoundary t (coverage.refine fun _ m => .assume (.tail _ m)) grid)).1

/-- A section with stronger prescriptions can be forgotten to the
underlying type and then checked against the weaker prescriptions. -/
theorem weakenSection (s : System L Γ A l b) (t : System L Γ A l r)
    {v : Expr} (hv : Derivable L (.hasType Γ v (b.restriction A)))
    (covered : TopeEntails Γ.cubes (r.cover :: Γ.topes) b.cover)
    (grid : ∀ a ∈ b.arms, ∀ c ∈ r.arms, FaceCell.Meets L Γ A a c) :
    Derivable L (.hasType Γ (v.cast (b.restriction A) A) (r.restriction A)) := by
  have cast := Derivable.restrictForgetApply s.formed s.onUnion.typed hv
  refine (t.introduce cast ?_).1
  have eq := s.compareBoundary t covered grid
  have h : Γ.topes.all (Tope.checkScope Γ.cubes) := s.formed.checkedContext.topeScope
  have localTy := (derive s.formed s.scope s.branches (Ψ := b.cover :: r.cover :: Γ.topes)
    (by simp only [List.all_cons, s.scope, t.scope, h, Bool.and_self])
    (fun _ m => .tail _ (.tail _ m)) (.assume (.head _))).typed
  exact .termTrans (.termEqStep (cast.assumeFace t.scope) eq.termEqTyped.1
    (.restrictBoundary (s.formed.assumeFace t.scope) localTy (hv.assumeFace t.scope) covered)) eq

theorem invariant (s : System L Γ A l b) (t : System L Γ A l r)
    (covered : TopeEntails Γ.cubes (r.cover :: Γ.topes) b.cover)
    (reverse : TopeEntails Γ.cubes (b.cover :: Γ.topes) r.cover)
    (grid : ∀ a ∈ b.arms, ∀ c ∈ r.arms, FaceCell.Meets L Γ A a c)
    (sb : (b.restriction A).checkScope Γ.cubes Γ.types.length)
    (sr : (r.restriction A).checkScope Γ.cubes Γ.types.length) :
    Derivable L (.typeEq Γ (b.restriction A) (r.restriction A) l) := by
  have base : A.checkScope Γ.cubes Γ.types.length :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sb).1).1
  apply Derivable.restrictCongr s.formation t.formation (s.formed.typeEqRefl base)
    _ reverse covered sb sr
  have h : Γ.topes.all (Tope.checkScope Γ.cubes) := s.formed.checkedContext.topeScope
  exact (s.compareBoundary t covered grid).refineTopes (Ψ := r.cover :: b.cover :: Γ.topes)
    (by simp only [Judgment.context, Context.withFace, List.all_cons, s.scope, t.scope, h, Bool.and_self])
    (fun _ m => .assume (List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _)) m))

end Faces.System

structure RestrictedCase where
  branches : Faces
  boundary : Faces
  ty : Expr
  level : Level
  coverage : TopeCert
  admission : Admission
  cells : List (List FaceCell)

/-- The two local systems and their comparisons are shared by
restricted cases, directed weakening and invariant equality. -/
structure Alignment (L : UniverseLimits) (Γ : Context) (A : Expr) (l : Level)
    (b r : Faces) : Prop where
  source : Faces.System L Γ A l b
  target : Faces.System L Γ A l r
  grid : ∀ a ∈ b.arms, ∀ c ∈ r.arms, FaceCell.Meets L Γ A a c

def Alignment.check (L : UniverseLimits) (Γ : Context) (A : Expr) (l : Level)
    (b r : Faces) (cells : List (List FaceCell)) :
    Option (FaceCell.Evidence L (Alignment L Γ A l b r)) := do
  let grid ← FaceCell.grid L Γ A b r cells
  if scope : b.cover.checkScope Γ.cubes then
    if faces : r.cover.checkScope Γ.cubes then
      let rows := b.pairwise Γ A
      let laws := r.pairwise Γ A
      return ⟨.isType Γ A l :: (rows ++ (laws ++ grid.premises)), fun p => by
        obtain ⟨br, rest⟩ := ConversionPlan.Premises.separate rows (laws ++ grid.premises) p.2
        obtain ⟨bd, crossed⟩ := ConversionPlan.Premises.separate laws grid.premises rest
        exact ⟨⟨p.1, scope, Faces.assemble p.1 scope br⟩, ⟨p.1, faces, Faces.assemble p.1 faces bd⟩,
          grid.derive crossed⟩⟩
    else none
  else none

def RestrictedCase.plan (q : RestrictedCase) (L : UniverseLimits) (Γ : Context) :
    Option (ConversionPlan L) := do
  let b := q.branches
  let r := q.boundary
  let _ ← Admission.check Γ (b.arms.map FaceArm.face) q.admission
  let inputs ← Alignment.check L Γ q.ty q.level b r q.cells
  if cov : verifyTopeCert Γ.cubes Γ.topes q.coverage b.cover then
    return ⟨.hasType Γ b.term (r.restriction q.ty), inputs.premises, fun p =>
      let c := inputs.derive p
      c.source.restricted c.target (verifyTopeCert_sound cov) c.grid⟩
  else none

inductive BoundaryComparison where
  | weaken (sectionTerm : Expr)
  | invariant (reverse : TopeCert)

structure BoundaryChange where
  source : Faces
  target : Faces
  ty : Expr
  level : Level
  coversTarget : TopeCert
  cells : List (List FaceCell)
  action : BoundaryComparison

/-- Compare two already formed restrictions at the same underlying
type. Neither list has to cover the entire ambient context. -/
def BoundaryChange.plan (q : BoundaryChange) (L : UniverseLimits) (Γ : Context) :
    Option (ConversionPlan L) := do
  let b := q.source
  let r := q.target
  let S := b.restriction q.ty
  let T := r.restriction q.ty
  let inputs ← Alignment.check L Γ q.ty q.level b r q.cells
  if cov : verifyTopeCert Γ.cubes (r.cover :: Γ.topes) q.coversTarget b.cover then
    match q.action with
    | .weaken v =>
      return ⟨.hasType Γ (v.cast S q.ty) T, .hasType Γ v S :: inputs.premises, fun p =>
        let c := inputs.derive p.2
        c.source.weakenSection c.target p.1 (verifyTopeCert_sound cov) c.grid⟩
    | .invariant reverse =>
      if checks : verifyTopeCert Γ.cubes (b.cover :: Γ.topes) reverse r.cover = true ∧
          S.checkScope Γ.cubes Γ.types.length = true ∧ T.checkScope Γ.cubes Γ.types.length = true then
        return ⟨.typeEq Γ S T q.level, inputs.premises, fun p =>
          let c := inputs.derive p
          c.source.invariant c.target (verifyTopeCert_sound cov)
            (verifyTopeCert_sound checks.1) c.grid checks.2.1 checks.2.2⟩
      else none
  else none

/-- A repeated syntactic value computes before any particular guard
is known. Its ambient typing is an explicit premise. -/
theorem Faces.System.common {L Γ A l} {b : Faces} {v : Expr} (s : Faces.System L Γ A l b)
    (coverage : TopeEntails Γ.cubes Γ.topes b.cover)
    (typed : Derivable L (.hasType Γ v A))
    (same : ∀ a ∈ b.arms, a.value = v) :
    Derivable L (.termEq Γ b.term v A) := by
  apply Derivable.termSymm
  have eq := Faces.compareOnUnion (Ψ := Γ.topes) s.formed s.scope s.branches
    (List.Subset.refl _) typed (by
      intro a ma
      rw [same a ma]
      have h := typed.assumeFace (Faces.faceScope (Γ := Γ) ma s.scope)
      exact .termEqStep h h (.termRefl h))
  exact eq.refineTopes typed.checkedContext.topeScope fun _ m =>
    (List.mem_cons.mp m).elim (fun e => e.symm ▸ coverage) .assume

structure CommonCase where
  branches : Faces
  ty : Expr
  level : Level
  value : Expr
  coverage : TopeCert
  admission : Admission

def CommonCase.plan (q : CommonCase) (L : UniverseLimits) (Γ : Context) :
    Option (ConversionPlan L) := do
  let b := q.branches
  let _ ← Admission.check Γ (b.arms.map FaceArm.face) q.admission
  if scope : b.cover.checkScope Γ.cubes then
    if cov : verifyTopeCert Γ.cubes Γ.topes q.coverage b.cover then
      if same : ∀ a ∈ b.arms, a.value = q.value then
        return ⟨.termEq Γ b.term q.value q.ty,
          .isType Γ q.ty q.level :: .hasType Γ q.value q.ty :: b.pairwise Γ q.ty, fun p =>
            Faces.System.common (b := b) ⟨p.1, scope, Faces.assemble p.1 scope p.2.2⟩
              (verifyTopeCert_sound cov) p.2.1 same⟩
      else none
    else none
  else none

end RzkCore.FullVerify
