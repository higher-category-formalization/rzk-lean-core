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

theorem restricted (s : System L Γ A l b) (t : System L Γ A l r)
    (coverage : TopeEntails Γ.cubes Γ.topes b.cover)
    (grid : ∀ a ∈ b.arms, ∀ c ∈ r.arms, FaceCell.Meets L Γ A a c) :
    Derivable L (.hasType Γ b.term (r.restriction A)) := by
  have h : Γ.topes.all (Tope.checkScope Γ.cubes) := s.formed.checkedContext.topeScope
  have typed := (derive s.formed s.scope s.branches h (List.Subset.refl _) coverage).typed
  refine (t.introduce typed ?_).1
  have covered : TopeEntails Γ.cubes (r.cover :: Γ.topes) b.cover :=
    coverage.refine fun _ m => .assume (.tail _ m)
  apply glue (Γ := Γ.withFace r.cover) (b := b) s.scope covered (typed.assumeFace t.scope) t.onUnion.typed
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

end Faces.System

structure RestrictedCase where
  branches : Faces
  boundary : Faces
  ty : Expr
  level : Level
  coverage : TopeCert
  admission : Admission
  cells : List (List FaceCell)

def RestrictedCase.plan (q : RestrictedCase) (L : UniverseLimits) (Γ : Context) :
    Option (ConversionPlan L) := do
  let b := q.branches
  let r := q.boundary
  let _ ← Admission.check Γ (b.arms.map FaceArm.face) q.admission
  let grid ← FaceCell.grid L Γ q.ty b r q.cells
  if scope : b.cover.checkScope Γ.cubes then
    if faces : r.cover.checkScope Γ.cubes then
      if cov : verifyTopeCert Γ.cubes Γ.topes q.coverage b.cover then
        let rows := b.pairwise Γ q.ty
        let laws := r.pairwise Γ q.ty
        return ⟨.hasType Γ b.term (r.restriction q.ty),
          .isType Γ q.ty q.level :: (rows ++ (laws ++ grid.premises)), fun p => by
            obtain ⟨br, rest⟩ := ConversionPlan.Premises.separate rows (laws ++ grid.premises) p.2
            obtain ⟨bd, cells⟩ := ConversionPlan.Premises.separate laws grid.premises rest
            exact Faces.System.restricted (b := b) (r := r)
              ⟨p.1, scope, Faces.assemble p.1 scope br⟩ ⟨p.1, faces, Faces.assemble p.1 faces bd⟩
              (verifyTopeCert_sound cov) (grid.derive cells)⟩
      else none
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
