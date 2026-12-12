import RzkCore.FaceAdmission
import RzkCore.ConversionCertificate

/-!
# Ordinary recOR with finitely many faces

The resolved input is a nonempty sequence with one common result type.
A split checks agreement of its first branch with the compiled suffix
on their overlap. This stronger certificate lets the binary kernel derive
computation on every arm, hence agreement of every pair on its overlap.
No choice of a preferred arm or decidability of face membership is needed.
The empty case is already the separate recBOT rule.
-/

namespace RzkCore.FullVerify

structure FaceArm where
  face : Tope
  value : Expr
  deriving DecidableEq

inductive Faces where
  | last (arm : FaceArm)
  | more (arm : FaceArm) (rest : Faces)

namespace Faces

def arms : Faces → List FaceArm
  | .last a => [a]
  | .more a rest => a :: rest.arms

def cover : Faces → Tope
  | .last a => a.face
  | .more a rest => .disj a.face rest.cover

def term : Faces → Expr
  | .last a => a.value
  | .more a rest => .recOr a.face a.value rest.cover rest.term

/-- All branch typings use their original local context. A suffix guard
is added only to the corresponding overlap judgment. -/
def obligations (Γ : Context) (A : Expr) : Faces → List Judgment
  | .last a => [.hasType (Γ.withFace a.face) a.value A]
  | .more a rest =>
    .hasType (Γ.withFace a.face) a.value A ::
    .termEq ((Γ.withFace a.face).withFace rest.cover) a.value rest.term A ::
    rest.obligations Γ A

variable {L : UniverseLimits} {Γ : Context} {A : Expr} {l : Level}
  {a : FaceArm} {b : Faces} {Ψ : TopeCtx}

theorem covers (mem : a ∈ b.arms) (ha : TopeEntails Γ.cubes Ψ a.face) :
    TopeEntails Γ.cubes Ψ b.cover := by
  induction b with
  | last => simp only [arms, List.mem_singleton] at mem; subst a; exact ha
  | more _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact .disjIntroL ha
    · exact .disjIntroR (ih tail)

structure Result (L : UniverseLimits) (Γ : Context) (A : Expr) (b : Faces) : Prop where
  typed : Derivable L (.hasType Γ b.term A)
  computes : ∀ a ∈ b.arms, TopeEntails Γ.cubes Γ.topes a.face →
    Derivable L (.termEq Γ b.term a.value A)

theorem Result.agree {c : FaceArm} (r : Result L Γ A b) (ma : a ∈ b.arms)
    (mc : c ∈ b.arms) (ha : TopeEntails Γ.cubes Γ.topes a.face)
    (hc : TopeEntails Γ.cubes Γ.topes c.face) :
    Derivable L (.termEq Γ a.value c.value A) :=
  .termTrans (.termSymm (r.computes a ma ha)) (r.computes c mc hc)

private theorem localize {φ : Tope} {v : Expr}
    (h : Derivable L (.hasType (Γ.withFace φ) v A))
    (sorted : Ψ.all (Tope.checkScope Γ.cubes)) (inc : Γ.topes ⊆ Ψ)
    (active : TopeEntails Γ.cubes Ψ φ) :
    Derivable L (.hasType {Γ with topes := Ψ} v A) :=
  h.refineTopes sorted fun _ m => (List.mem_cons.mp m).elim
    (fun e => e.symm ▸ active) (fun t => .assume (inc t))

/-- The same replay works after adding any well-scoped hypotheses.
The induction hypothesis applies both under the suffix guard and in
the current context whenever a specific suffix branch is active. -/
theorem derive (formed : Derivable L (.isType Γ A l))
    (scope : b.cover.checkScope Γ.cubes)
    (kids : ConversionPlan.Premises L (b.obligations Γ A))
    (sorted : Ψ.all (Tope.checkScope Γ.cubes)) (inc : Γ.topes ⊆ Ψ)
    (covered : TopeEntails Γ.cubes Ψ b.cover) :
    Result L {Γ with topes := Ψ} A b := by
  induction b generalizing Ψ with
  | last x =>
    have t := localize (Γ := Γ) kids.1 sorted inc covered
    refine ⟨t, ?_⟩
    intro y mem _
    simp only [arms, List.mem_singleton] at mem
    subst y
    exact .termEqStep t t (.termRefl t)
  | more x rest ih =>
    let Δ := {Γ with topes := Ψ}
    have scopes : x.face.checkScope Γ.cubes = true ∧ rest.cover.checkScope Γ.cubes = true :=
      Bool.and_eq_true_iff.mp scope
    have left : Derivable L (.hasType (Δ.withFace x.face) x.value A) :=
      localize (Γ := Γ) kids.1 (Ψ := x.face :: Ψ)
        (by simp only [List.all_cons, scopes.1, sorted, Bool.and_self])
        (fun _ m => .tail _ (inc m)) (.assume (.head _))
    have right := ih (Ψ := rest.cover :: Ψ) scopes.2 kids.2.2
      (by simp only [List.all_cons, scopes.2, sorted, Bool.and_self])
      (fun _ m => .tail _ (inc m)) (.assume (.head _))
    have eq : Derivable L (.termEq ((Δ.withFace x.face).withFace rest.cover)
        x.value rest.term A) :=
      kids.2.1.refineTopes (Ψ := rest.cover :: x.face :: Ψ)
        (by simp only [List.all_cons, scopes.1, scopes.2, sorted,
          Judgment.context, Context.withFace, Bool.and_self]) (by
          intro φ m
          apply TopeEntails.assume
          exact List.cons_subset_cons _ (List.cons_subset_cons _ inc) m)
    have ty : Derivable L (.hasType Δ (.recOr x.face x.value rest.cover rest.term) A) :=
      .recOrEq (formed.refineTopes sorted fun _ m => .assume (inc m)) left right.typed eq covered
    refine ⟨ty, ?_⟩
    intro y mem active
    rcases List.mem_cons.mp mem with rfl | m
    · exact .termEqStep ty (localize (Γ := Γ) kids.1 sorted inc active)
        (.recOrBetaLeft ty left active)
    · have onTail := covers (Γ := Γ) m (Ψ := Ψ) active
      have r := ih scopes.2 kids.2.2 sorted inc onTail
      exact .termTrans (.termEqStep ty r.typed (.recOrBetaRight ty right.typed onTail))
        (r.computes y m active)

theorem faceScope (mem : a ∈ b.arms) (scope : b.cover.checkScope Γ.cubes) :
    a.face.checkScope Γ.cubes := by
  induction b with
  | last => simp only [arms, List.mem_singleton] at mem; subst a; exact scope
  | more _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact (Bool.and_eq_true_iff.mp scope).1
    · exact ih tail (Bool.and_eq_true_iff.mp scope).2

/-- In particular every pair of original arms agrees on its own
intersection, even when neither branch is the first in the list. -/
theorem coherent {c : FaceArm} (formed : Derivable L (.isType Γ A l))
    (scope : b.cover.checkScope Γ.cubes)
    (kids : ConversionPlan.Premises L (b.obligations Γ A))
    (ma : a ∈ b.arms) (mc : c ∈ b.arms) :
    Derivable L (.termEq ((Γ.withFace a.face).withFace c.face) a.value c.value A) := by
  let Φ := c.face :: a.face :: Γ.topes
  have ha : TopeEntails Γ.cubes Φ a.face := .assume (.tail _ (.head _))
  have hc : TopeEntails Γ.cubes Φ c.face := .assume (.head _)
  have sorted : Φ.all (Tope.checkScope Γ.cubes) := by
    have base : Γ.topes.all (Tope.checkScope Γ.cubes) := formed.checkedContext.topeScope
    simp only [Φ, List.all_cons, faceScope (Γ := Γ) ma scope,
      faceScope (Γ := Γ) mc scope, base, Bool.and_self]
  exact (derive formed scope kids sorted (fun _ m => .tail _ (.tail _ m))
    (covers (Γ := Γ) ma ha)).agree ma mc ha hc

end Faces

structure FaceStep where
  branches : Faces
  ty : Expr
  level : Level
  coverage : TopeCert
  compute : Option (FaceArm × TopeCert)

/-- Only the first `extra` hypotheses may have been added since the
source site. The whole list is admitted and typed in that earlier
context. An equation can then use the additional hypotheses. -/
def FaceStep.plan (q : FaceStep) (admission : Admission) (extra : Nat)
    (L : UniverseLimits) (Γ : Context) : Option (ConversionPlan L) := do
  guard (extra ≤ Γ.topes.length)
  let site := {Γ with topes := Γ.topes.drop extra}
  let b := q.branches
  let _ ← Admission.check site (b.arms.map FaceArm.face) admission
  let premises := Judgment.isType site q.ty q.level :: b.obligations site q.ty
  if sorted : Γ.topes.all (Tope.checkScope Γ.cubes) then
    if scope : b.cover.checkScope Γ.cubes then
      if hc : verifyTopeCert site.cubes site.topes q.coverage b.cover then
        have inc : site.topes ⊆ Γ.topes := List.drop_subset _ _
        have result : ConversionPlan.Premises L premises → Faces.Result L Γ q.ty b :=
          fun kids => Faces.derive (Γ := site) kids.1 scope kids.2 sorted inc
            ((verifyTopeCert_sound hc).refine fun _ h => .assume (inc h))
        match q.compute with
        | none => return ⟨.hasType Γ b.term q.ty, premises, fun kids => (result kids).typed⟩
        | some (a, cert) =>
          if mem : a ∈ b.arms then
            if active : verifyTopeCert Γ.cubes Γ.topes cert a.face then
              return ⟨.termEq Γ b.term a.value q.ty, premises,
                fun kids => (result kids).computes a mem (verifyTopeCert_sound active)⟩
            else none
          else none
      else none
    else none
  else none

theorem FaceStep.admitted {q : FaceStep} {w extra L Γ plan}
    (ok : q.plan w extra L Γ = some plan) :
    Admission.Valid {Γ with topes := Γ.topes.drop extra} (q.branches.arms.map FaceArm.face) := by
  cases h : Admission.check {Γ with topes := Γ.topes.drop extra}
      (q.branches.arms.map FaceArm.face) w with
  | some valid => exact valid.down
  | none =>
    by_cases size : extra ≤ Γ.topes.length <;> simp [FaceStep.plan, guard, size, h] at ok

end RzkCore.FullVerify
