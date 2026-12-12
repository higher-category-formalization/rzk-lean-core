import RzkCore.PatternCompilation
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
/-- Local specialization of a resolved match with an explicit motive.
The subject denotes the supplied point. The two keys identify earlier
judgments under the generic guard, before substitution at that point. -/
structure ShapeMatch where
  owner : DeclarationId
  subject : String
  family : DeclarationKey
  method : DeclarationKey
  point : ShapeStep
  written : Patterns.Match

namespace ShapeMatch

open Patterns.Guarded

variable (q : ShapeMatch) {L : UniverseLimits} {Γ : Context}
  {prior : List CheckedDeclaration}

def goal (compute : Bool) (h : CubeTyping Γ.cubes q.point.argument q.point.cube) : Judgment :=
  let σ := CubeSubst.single h
  let value := Expr.shapeApp (.shapeLam q.point.cube q.point.guard q.point.body) q.point.argument
  let ty := q.point.family.substCube σ
  if compute then .convTerm Γ value (q.point.body.substCube σ) ty
  else .hasType Γ value ty

theorem derive (compute : Bool)
    (decl : checkDeclaration (L := L) ⟨prior, []⟩ Γ q.point.cube q.point.guard = true)
    (field : checkField Γ q.point.cube q.point.guard q.point.argument q.point.evidence = true)
    (distinct : q.method.source ≠ q.family.source)
    (spine : Spine q.owner q.subject q.family.source q.method.source q.written)
    (kids : ConversionPlan.Premises L (q.point.obligations Γ)) :
    Derivable L (q.goal (Γ := Γ) compute (fieldOfCheck field).sorted) := by
  let s := (declaration kids.1 decl).1
  let w : Inputs s := ⟨q.owner, q.subject, .point (fieldOfCheck field),
    q.family.source, q.method.source, distinct,
    ⟨q.point.family, q.point.body, kids.2.1, kids.2.2.1⟩⟩
  have a : Applied w q.written := ⟨spine⟩
  cases compute
  · exact a.checked.1
  · exact a.checked.2

def plan (compute : Bool) (L : UniverseLimits) (prior : List CheckedDeclaration)
    (Γ : Context) : Option (ConversionPlan L) := do
  guard (q.owner.name == "Shape" && q.subject != "" && q.subject != "_")
  guard q.point.constant.isNone
  let spine ← (checkSpine q.owner q.subject q.family.source q.method.source q.written).toOption
  if distinct : q.method.source ≠ q.family.source then
    if decl : checkDeclaration (L := L) ⟨prior, []⟩ Γ q.point.cube q.point.guard then
      if field : checkField Γ q.point.cube q.point.guard q.point.argument q.point.evidence then
        return ⟨q.goal (Γ := Γ) compute (fieldOfCheck field).sorted, q.point.obligations Γ,
          q.derive compute decl field distinct spine⟩
      else none
    else none
  else none

end ShapeMatch
end RzkCore.FullVerify
