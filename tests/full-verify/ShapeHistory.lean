import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace ShapeHistoryTests

private def Γ : Context := ⟨[], [], []⟩
private def face := Tope.eq (.var 0) .zero
private def Δ := Γ.withCubeGuard .interval face
private def T := Expr.unitType
private def t := Expr.unit
private def base := Proof.node (.core .base)
private def form := Proof.node .unitType [base]
private def introT := Proof.node .unit [base]
private def request : ShapeStep :=
  ⟨.interval, face, T, t, .zero, .eqRefl, some T⟩
private def goal :=
  Judgment.convTerm Γ (.shapeApp (.shapeLam .interval face t) .zero) t T

private def decl (name : String) (j : Judgment) (height := 2) : DeclarationInstance :=
  ⟨⟨"local", "shape", "tests/realization/ordinary.rzk", [], name⟩, [],
   ⟨0, [], [], []⟩, ⟨[], height, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩

private def branch := decl "method" (.hasType Δ t T)
private def result := decl "constant" (.isType Γ T .zero)
private def law := decl "beta" goal
private def program (d : DeclarationInstance) := submit law
  (.node (.shapePoint request) [base, form, ref d, ref result])
private def history (d : DeclarationInstance) :=
  run [] [submit d introT, submit result form, program d]

-- Both the guarded method and the ambient type contribute to conversion.
#guard (history branch).map (fun ds => ds.map (fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations))) =
    some [([], [useOf branch, useOf result]), ([], []), ([], [])]
#guard (history (decl "method" (.hasType Γ t T))).isNone
#guard (history (decl "method" (.hasType Δ t T) 3)).isNone
#guard (run [] [submit branch introT, program branch, submit result form]).isNone

-- Vary only the unreferenced name visible to the local presentation.
private def withName (name : String) :=
  run [] [submit (decl name (.hasType Γ t T)) introT,
          submit law (.node (.shapePoint request) [base, form, introT, form])]
#guard (withName "other").isSome
#guard (withName "Shape").isNone
#guard (withName "point").isNone
#guard (withName "rec-Shape").isNone
#guard (withName "ind-sharp-Shape").isNone

end ShapeHistoryTests
