import RzkCore.ShapeRealization
import RzkCore.ConversionCertificate

/-!
# Local computation for a realized shape

The request describes a specialized ordinary ind-Shape or rec-Shape
method at a point. The point has a cube argument with a tope certificate.
Replay translates application at this constructor to guarded shape beta.
The local declaration reserves names against the ordinary prefix for this
step only. It does not install a global family or a modal eliminator.
-/

namespace RzkCore.FullVerify

open RealizedShape

structure ShapeStep where
  cube : Cube
  guard : Tope
  family : Expr
  body : Expr
  argument : CubeTerm
  evidence : TopeCert
  /-- For recursion the entire generic family must weaken this ambient
  type, even when another family agrees at the supplied point. -/
  constant : Option Expr

namespace ShapeStep

variable (q : ShapeStep) {L : UniverseLimits} {Γ : Context}
  {prior : List CheckedDeclaration}

def obligations (Γ : Context) : List Judgment :=
  let Δ := Γ.withCubeGuard q.cube q.guard
  [.isContext Γ, .isType Δ q.family .zero, .hasType Δ q.body q.family] ++
    q.constant.toList.map fun C => .isType Γ C .zero

def goal (sorted : CubeTyping Γ.cubes q.argument q.cube) : Judgment :=
  let σ := CubeSubst.single sorted
  .convTerm Γ (.shapeApp (.shapeLam q.cube q.guard q.body) q.argument)
    (q.body.substCube σ) (q.constant.getD (q.family.substCube σ))

theorem derive
    (decl : checkDeclaration (L := L) ⟨prior, []⟩ Γ q.cube q.guard = true)
    (field : checkField Γ q.cube q.guard q.argument q.evidence = true)
    (constant : ∀ C ∈ q.constant, q.family = C.substCube (.weaken q.cube Γ.cubes))
    (kids : ConversionPlan.Premises L (q.obligations Γ)) :
    Derivable L (q.goal (Γ := Γ) (fieldOfCheck field).sorted) := by
  let s := (declaration kids.1 decl).1
  let m : Method s := ⟨q.family, q.body, kids.2.1, kids.2.2.1⟩
  let x : Shape s := .point (fieldOfCheck field)
  unfold goal
  cases e : q.constant with
  | none => exact m.beta x
  | some C =>
    have h := kids.2.2.2
    simp only [e, Option.toList, List.map] at h
    exact m.rec_beta (C := C) ⟨h.1, constant C e⟩ x

def plan (L : UniverseLimits) (prior : List CheckedDeclaration) (Γ : Context) :
    Option (ConversionPlan L) :=
  if decl : checkDeclaration (L := L) ⟨prior, []⟩ Γ q.cube q.guard then
    if field : checkField Γ q.cube q.guard q.argument q.evidence then
      if constant : ∀ C ∈ q.constant, q.family = C.substCube (.weaken q.cube Γ.cubes) then
        some ⟨q.goal (Γ := Γ) (fieldOfCheck field).sorted, q.obligations Γ,
          q.derive decl field constant⟩
      else none
    else none
  else none

end ShapeStep
end RzkCore.FullVerify
