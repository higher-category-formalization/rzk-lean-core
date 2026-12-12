import RzkCore.FaceReplay

/-!
# Specified boundaries on a finite union of faces

Compile a nonempty system of boundary prescriptions to a single
restriction on their union. Its recOR only needs to cover the union.
The supplied section is compared with that boundary under the union,
and its equality with every prescription follows by refinement.
-/

namespace RzkCore.FullVerify

namespace Faces

variable {L : UniverseLimits} {Γ : Context} {A t : Expr} {l : Level} {b : Faces}

def restriction (b : Faces) (A : Expr) := Expr.restrict A b.cover b.term

structure System (L : UniverseLimits) (Γ : Context) (A : Expr) (l : Level)
    (b : Faces) : Prop where
  formed : Derivable L (.isType Γ A l)
  scope : b.cover.checkScope Γ.cubes
  branches : ConversionPlan.Premises L (b.obligations Γ A)

namespace System

variable (s : System L Γ A l b)
include s

theorem onUnion : Result L (Γ.withFace b.cover) A b :=
  derive s.formed s.scope s.branches
    (Ψ := b.cover :: Γ.topes) (by
      have h : Γ.topes.all (Tope.checkScope Γ.cubes) := s.formed.checkedContext.topeScope
      simp only [List.all_cons, s.scope, h, Bool.and_self])
    (fun _ m => .tail _ m) (.assume (.head _))

theorem formation : Derivable L (.isType Γ (b.restriction A) l) :=
  .restrictForm s.formed s.onUnion.typed

/-- Recover each local equality, including a non-leading boundary with
an overhanging face. All statements retain the ambient hypotheses. -/
theorem prescribed (eq : Derivable L (.termEq (Γ.withFace b.cover) t b.term A))
    {a : FaceArm} (mem : a ∈ b.arms) :
    Derivable L (.termEq (Γ.withFace a.face) t a.value A) := by
  let Ψ := a.face :: Γ.topes
  have active : TopeEntails Γ.cubes Ψ a.face := .assume (.head _)
  have union := covers (Γ := Γ) mem active
  have sorted : Ψ.all (Tope.checkScope Γ.cubes) := by
    have h : Γ.topes.all (Tope.checkScope Γ.cubes) := s.formed.checkedContext.topeScope
    simp only [Ψ, List.all_cons, faceScope (Γ := Γ) mem s.scope, h, Bool.and_self]
  have r := derive s.formed s.scope s.branches sorted (fun _ m => .tail _ m) union
  have e : Derivable L (.termEq (Γ.withFace a.face) t b.term A) :=
    eq.refineTopes sorted fun _ m => (List.mem_cons.mp m).elim
      (fun h => h.symm ▸ union) (fun h => .assume (.tail _ h))
  exact .termTrans e (r.computes a mem active)

theorem introduce (ht : Derivable L (.hasType Γ t A))
    (eq : Derivable L (.termEq (Γ.withFace b.cover) t b.term A)) :
    Derivable L (.hasType Γ t (b.restriction A)) ∧
    ∀ a ∈ b.arms, Derivable L (.termEq (Γ.withFace a.face) t a.value A) :=
  ⟨.restrictIntroEq s.formation ht eq, fun _ mem => s.prescribed eq mem⟩

theorem computeAfter (ht : Derivable L (.hasType Γ t (b.restriction A)))
    {Ψ : TopeCtx} (sorted : Ψ.all (Tope.checkScope Γ.cubes)) (inc : Γ.topes ⊆ Ψ)
    {a : FaceArm} (mem : a ∈ b.arms) (active : TopeEntails Γ.cubes Ψ a.face) :
    Derivable L (.termEq {Γ with topes := Ψ} (t.cast (b.restriction A) A) a.value A) := by
  have union := covers (Γ := Γ) mem active
  have r := derive s.formed s.scope s.branches sorted inc union
  have formed : Derivable L (.isType {Γ with topes := Ψ} A l) :=
    s.formed.refineTopes sorted fun _ m => .assume (inc m)
  have sectionTy : Derivable L (.hasType {Γ with topes := Ψ} t (b.restriction A)) :=
    ht.refineTopes sorted fun _ m => .assume (inc m)
  have partialTy := derive s.formed s.scope s.branches (Ψ := b.cover :: Ψ)
    (by simp only [List.all_cons, s.scope, sorted, Bool.and_self])
    (fun _ m => .tail _ (inc m)) (.assume (.head _))
  exact .termTrans (.termEqStep (.restrictForgetApply formed partialTy.typed sectionTy)
    r.typed (.restrictBoundary formed partialTy.typed sectionTy union)) (r.computes a mem active)

end System
end Faces

inductive BoundaryAction where
  | form
  | introduce (sectionTerm : Expr) (admission : Admission)
  | compute (sectionTerm : Expr) (arm : FaceArm) (active : TopeCert)

structure BoundaryStep where
  branches : Faces
  ty : Expr
  level : Level
  action : BoundaryAction

/-- Only checking a fresh section against a restricted type requires
each face to meet the original context. Forming the type and computing
a previously typed section allow disjoint sibling prescriptions. -/
def BoundaryStep.plan (q : BoundaryStep) (extra : Nat)
    (L : UniverseLimits) (Γ : Context) : Option (ConversionPlan L) := do
  guard (extra ≤ Γ.topes.length)
  let site := {Γ with topes := Γ.topes.drop extra}
  let b := q.branches
  let R := b.restriction q.ty
  let premises := Judgment.isType site q.ty q.level :: b.pairwise site q.ty
  if sorted : Γ.topes.all (Tope.checkScope Γ.cubes) then
    if scope : b.cover.checkScope Γ.cubes then
      have inc : site.topes ⊆ Γ.topes := List.drop_subset _ _
      have system : ConversionPlan.Premises L premises → Faces.System L site q.ty q.level b :=
        fun p => ⟨p.1, scope, Faces.assemble p.1 scope p.2⟩
      match q.action with
      | .form =>
        return ⟨.isType Γ R q.level, premises, fun p => by
          exact (system p).formation.refineTopes (Ψ := Γ.topes) sorted fun _ m => .assume (inc m)⟩
      | .introduce t w =>
        let _ ← Admission.check site (b.arms.map FaceArm.face) w
        let laws := b.equations site q.ty t
        return ⟨.hasType Γ t R, .hasType site t q.ty :: (laws ++ premises),
          fun p => by
            obtain ⟨eqs, inputs⟩ := ConversionPlan.Premises.separate laws premises p.2
            have s := system inputs
            have e := Faces.compareOnUnion (Ψ := site.topes) s.formed s.scope s.branches
              (fun _ m => m) p.1 (Faces.equationAt eqs)
            exact (s.introduce p.1 e).1.refineTopes (Ψ := Γ.topes) sorted fun _ m => .assume (inc m)⟩
      | .compute t a cert =>
        if mem : a ∈ b.arms then
          if active : verifyTopeCert Γ.cubes Γ.topes cert a.face then
            return ⟨.termEq Γ (t.cast R q.ty) a.value q.ty, .hasType site t R :: premises,
              fun p => (system p.2).computeAfter p.1 sorted inc mem (verifyTopeCert_sound active)⟩
          else none
        else none
    else none
  else none

theorem BoundaryStep.admitted {q : BoundaryStep} {t w extra L Γ plan}
    (intro : q.action = .introduce t w) (ok : q.plan extra L Γ = some plan) :
    Admission.Valid {Γ with topes := Γ.topes.drop extra} (q.branches.arms.map FaceArm.face) := by
  cases h : Admission.check {Γ with topes := Γ.topes.drop extra}
      (q.branches.arms.map FaceArm.face) w with
  | some valid => exact valid.down
  | none =>
    by_cases size : extra ≤ Γ.topes.length <;>
      simp [BoundaryStep.plan, guard, size, intro, h] at ok

end RzkCore.FullVerify
