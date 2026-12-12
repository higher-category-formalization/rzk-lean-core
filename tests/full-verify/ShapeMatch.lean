import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify RzkCore.Patterns

namespace ShapeMatchTests

private def Γ : Context := ⟨[], [], []⟩
private def i := CubeTerm.var 0
private def face (x : CubeTerm) := Tope.eq x .zero
private def Δ := Γ.withCubeGuard .interval (face i)
private def T := Expr.unitType
private def t := Expr.unit
private def body (x : CubeTerm) := Expr.shapeApp (.shapeLam .interval (face i) t) x
private def R (x : CubeTerm) := Expr.restrict T (face x) (body x)
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def base := core .base
private def U := Proof.node .unitType [base]
private def u := Proof.node .unit [base]
private def applied :=
  core (.shapeApp .interval (face i) T (.shapeLam .interval (face i) t) i (.assume 0))
    [core (.shapeLam .interval (face i) T t .zero) [base, U, u]]
private def formed := core (.restrict T (face i) (body i) .zero) [U, applied]
private def typed :=
  core (.restrictIntro T (face i) (body i) (body i) .zero)
    [formed, applied, core (.conversion (.termRefl (body i) T)) [applied]]

private def name (n : String) : DeclarationId := ⟨"local", "sha", "m", [], n⟩
private def decl (n : String) (j : Judgment) (h := 2) : DeclarationInstance :=
  ⟨name n, [], ⟨0, [], [], []⟩, ⟨[], h, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩

private def F := decl "Family" (.isType Δ (R i) .zero)
private def m := decl "at-point" (.hasType Δ (body i) (R i))
private def site : Span := ⟨0, 1⟩
private def arm : Arm :=
  ⟨site, name "Shape", "point", ["i"], site, .app (.imported m.source) (.localName "i")⟩
private def written : Match :=
  ⟨site, site, site, .id, name "Shape", .localName "x", some (.imported F.source),
    some (.app (.imported F.source) (.localName "x")), [arm]⟩
private def point : ShapeStep := ⟨.interval, face i, R i, body i, .zero, .eqRefl, none⟩
private def q : ShapeMatch := ⟨name "Shape", "x", F.key, m.key, point, written⟩
private def redex (x : CubeTerm) := Expr.shapeApp (.shapeLam .interval (face i) (body i)) x
private def result := decl "value" (.hasType Γ (redex .zero) (R .zero))
private def beta := decl "beta" (.convTerm Γ (redex .zero) (body .zero) (R .zero))
private def cs := [base, ref F, ref m]
private def initDs := [submit F formed, submit m typed]
private def value (r : ShapeMatch) (kids := cs) := submit result (.node (.shapeMatch r false) kids)
private def accepted (r : ShapeMatch) := (run [] (initDs ++ [value r])).isSome

-- The same two references are ordinary dependencies for the application
-- and conversion dependencies for its point computation.
#guard (run [] (initDs ++ [value q, submit beta (.node (.shapeMatch q true) cs)])).map
  (fun ds => ds.map fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations)) =
  some [([], [useOf F, useOf m]), ([useOf F, useOf m], []), ([], []), ([], [])]
#guard accepted {q with written := {written with expected := none}}
#guard !accepted {q with point := {point with evidence := .assume 0}}
#guard !accepted {q with point := {point with constant := some T}}
#guard !accepted {q with written := {written with mode := .flat}}
#guard !accepted {q with written := {written with subject := .localName "y"}}
#guard !accepted {q with written := {written with into := none}}
#guard !accepted {q with written := {written with expected := some (.localName "x")}}
#guard !accepted {q with written := {written with arms := [arm, arm]}}
#guard !accepted {q with written := {written with arms := []}}
private def single (a : Arm) := accepted {q with written := {written with arms := [a]}}
#guard !single {arm with owner := name "Other"}
#guard !single {arm with constructor := "other"}
#guard !single {arm with names := ["i", "j"]}
#guard !single {arm with body := .app (.imported m.source) (.localName "j")}
#guard !single {arm with body := .app (.imported F.source) (.localName "i")}

-- All three declarations below have valid proofs. Equal judgments under
-- other keys, inline derivations and forward references must not suffice.
private def other := {m with source := {m.source with modulePath := "other"}}
private def aliasM := {q with method := other.key}
#guard (run [] (initDs ++ [submit other typed])).isSome
#guard (run [] (initDs ++ [submit other typed, value q [base, ref F, ref other]])).isNone
#guard (run [] (initDs ++ [submit other typed, value aliasM [base, ref F, ref other]])).isNone
#guard (run [] (initDs ++ [value q [base, formed, typed]])).isNone
#guard (run [] (initDs ++ [value q (cs ++ [base])])).isNone
#guard (run [] [submit F formed, value q, submit m typed]).isNone
#guard (run [] (initDs ++ [submit result (.node (.shapeMatch q true) cs)])).isNone
#guard (run [] (initDs ++ [submit (decl "wrong" (.convTerm Γ (redex .zero) (body .one)
  (R .zero))) (.node (.shapeMatch q true) cs)])).isNone

#print axioms Patterns.Guarded.checkSpine
#print axioms ShapeMatch.derive
#print axioms ShapeMatch.plan
#print axioms Rule.references
#print axioms checker
#print axioms run_sound
#print axioms closed_sound

end ShapeMatchTests
