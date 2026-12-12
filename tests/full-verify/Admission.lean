import RzkCore.FullVerify
import Semantics.Examples.FaceAdmission

open RzkCore RzkCore.FullVerify

namespace AdmissionTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def live := Tope.eq (.var 0) .zero
private def dead := Tope.eq (.var 0) .one
private def Γ : Context := ⟨[.interval], [live], []⟩
private def face (f : Tope) : FaceArm := ⟨f, .unit⟩
private def suffix (f : Tope) := Faces.more (face live) (.last (face f))
private def three (f : Tope) := Faces.more (face live) (suffix f)
private def T := Expr.unitType
private def t := Expr.unit
private def ctx := Proof.node (.core .base)
private def ht := Proof.node .unit [ctx]
private def hT := Proof.node .unitType [ctx]
private def conv (r : ConversionRule) (cs : List Proof) := Proof.node (.core (.conversion r)) cs
private def eq := conv (.termRefl t T) [ht]
private def headEq (f : Tope) :=
  let split := Proof.node (.core (.recOr T t t live f .zero (.assume 0))) [hT, ht, ht, eq]
  let beta := conv (.recOrBetaLeft T t t live f (.assume 1)) [split, ht]
  conv (.termSymm (suffix f).term t T) [beta]

private def pt (i : CubeTerm) : GuardWitness := ⟨[i], [.eqRefl, .eqRefl]⟩
private def here := pt .zero
private def atSite (f : Tope) (w : Admission) (n := 0) :=
  let q : FaceStep := ⟨three f, T, .zero, .disjIntroL (.assume 0), none⟩
  (checker L).verify (.hasType Γ (three f).term T)
    (.node (.faceList q w n) [hT, ht, headEq f, ht, eq, ht])

-- The first two guards already cover the original context. The last
-- guard must still have a witness satisfying the ambient hypotheses.
#guard atSite live (.points [here, here, here])
#guard !atSite dead (.points [here, here, here])
#guard !atSite dead (.points [here, here, pt .one])
#guard !atSite live (.points [here, here])
#guard !atSite live (.points [here, here, here, here])
#guard !atSite live (.points [here, here, ⟨[.star], [.eqRefl, .eqRefl]⟩])
#guard !atSite live (.points [here, here, ⟨[.zero], [.eqRefl]⟩])
#guard !atSite live (.impossible (.assume 0))
#guard !atSite live (.points [here, here, here]) 2

-- Prove rejection for every proposed admission at this exact site.
private theorem consistent : ¬ TopeEntails Γ.cubes Γ.topes .bot := by
  intro h
  have e := h.subst (CubeSubst.cons (I := .interval) (t := .zero) .zero (.empty []))
  have empty : TopeEntails [] [] .bot := e.refine (by
    intro ψ m
    change ψ ∈ [Tope.eq .zero .zero] at m
    simp only [List.mem_singleton] at m
    subst ψ
    exact .eqRefl)
  let p : Semantics.ShapeContexts.Points
      (Semantics.horizontalInterval.diagram.obj 0 0) [] := ⟨fun _ => .star, fun _ => .star⟩
  exact Semantics.ShapeContexts.entails_sound Semantics.horizontalInterval empty p
    (by simp [Semantics.ShapeContexts.satisfies])

private def rejected : FaceStep :=
  ⟨three dead, T, .zero, .disjIntroL (.assume 0), none⟩
example (w : Admission) : (rejected.plan w 0 L Γ).isNone := by
  cases h : rejected.plan w 0 L Γ with
  | none => rfl
  | some p =>
    have disjoint : TopeEntails Γ.cubes (dead :: Γ.topes) .bot :=
      .zeroNeOne (.eqTrans (.eqSymm (.assume (.tail _ (.head _)))) (.assume (.head _)))
    exact False.elim (Admission.notDisjoint (FaceStep.admitted h) consistent
      (φ := dead) (by decide) disjoint)

-- For a restriction the same obstruction applies to fresh section
-- checking. Type formation is allowed in this very context.
private def request (act : BoundaryAction) : BoundaryStep := ⟨suffix dead, T, .zero, act⟩
#guard (checker L).verify (.isType Γ ((suffix dead).restriction T) .zero)
  (.node (.boundaries (request .form) 0) [hT, ht, eq, ht])
example (w : Admission) : ((request (.introduce t w)).plan 0 L Γ).isNone := by
  cases h : (request (.introduce t w)).plan 0 L Γ with
  | none => rfl
  | some p =>
    have disjoint : TopeEntails Γ.cubes (dead :: Γ.topes) .bot :=
      .zeroNeOne (.eqTrans (.eqSymm (.assume (.tail _ (.head _)))) (.assume (.head _)))
    exact False.elim (Admission.notDisjoint (BoundaryStep.admitted rfl h) consistent
      (φ := dead) (by change dead ∈ [live, dead]; decide) disjoint)

-- An already contradictory source context takes the explicit exception.
private def absurdΓ := Γ.withFace .bot
private def impossible : FaceStep := ⟨.last (face dead), T, .zero, .botElim (.assume 0), none⟩
#guard (checker L).verify (.hasType absurdΓ t T)
  (.node (.faceList impossible (.impossible (.assume 0)) 0) [hT, ht])
#guard !(checker L).verify (.hasType absurdΓ t T)
  (.node (.faceList impossible (.impossible (.assume 1)) 0) [hT, ht])

#print axioms Admission.check
#print axioms Admission.notDisjoint
#print axioms FaceStep.admitted

end AdmissionTests
