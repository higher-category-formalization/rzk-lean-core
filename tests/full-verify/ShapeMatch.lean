import RzkCore.OrderedReplay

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

namespace InOrder

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def header : Shapes.Block := ⟨name "Shape", Γ, .interval, face i, base⟩
private def put := Ordered.Command.declareShape (L := L) header
private def useValue : Shapes.Use := ⟨q, false, result.instanceData.judgment⟩
private def useBeta : Shapes.Use := ⟨q, true, beta.instanceData.judgment⟩
private def get := Ordered.Command.useShape (L := L) useValue
private def step := Ordered.Command.useShape (L := L) useBeta
private def diag (cs : List (Ordered.Command L)) (ds := initDs) :=
  match Ordered.run ds cs with
  | .ok _ => none
  | .error err => some err

#guard diag [put, get, step] = none
#guard diag [get, put] = some (.shape .missing)
#guard diag [put, put] = some (.shape .duplicate)
#guard diag [.declareShape {header with owner := name "Other"}] = some (.shape .name)
#guard diag [.declareShape {header with owner := {q.owner with revision := "other"}}, get] =
  some (.shape .signature)
#guard diag [.declareShape {header with guard := .top}, get] = some (.shape .signature)
#guard diag [.declareShape {header with guard := face (.var 1)}] = some (.shape .declaration)
#guard diag [put, .useShape {useValue with compute := true}] = some (.shape .goal)
#guard diag [put, .useShape {useBeta with compute := false}] = some (.shape .goal)
#guard diag [put, .useShape {useValue with request := {q with
    point := {point with evidence := .assume 0}}}] = some (.shape .pattern)
#guard diag [put, .useShape {useValue with request := {q with
    written := {written with into := none}}}] = some (.shape .pattern)
#guard diag [put, get] [submit m typed] = some (.shape .family)
#guard diag [put, step] [submit F formed] = some (.shape .method)

-- The key and limits still agree. Replace the actual judgment in the ledger.
private def wrongF := decl "Family" (.isType Δ T .zero)
private def wrongM := decl "at-point" (.hasType Δ t T)
#guard diag [put] [submit wrongF U, submit wrongM u] = none
#guard diag [put, get] [submit wrongF U, submit m typed] = some (.shape .family)
#guard diag [put, step] [submit F formed, submit wrongM u] = some (.shape .method)
private def pointBlock : Locked.Block :=
  ⟨⟨name "Leaf", 0, false, [⟨"leaf", [], ⟨[], none⟩⟩]⟩, [], [[]]⟩
private def stream : List (Ordered.Command L) :=
  [put, get, .declare pointBlock, step, .declareCubes ⟨name "Box", "mk", [.op]⟩, get]
#guard (Ordered.run initDs stream).toOption.map (fun (_, rs) =>
    (Ordered.lookups stream rs).filterMap Ordered.Lookup.shapeUse) =
  some [(q.owner, [useOf F, useOf m], []), (q.owner, [], [useOf F, useOf m]),
    (q.owner, [useOf F, useOf m], [])]

#print axioms Shapes.bounds_agree
#print axioms Shapes.installed
#print axioms Shapes.resolved
#print axioms Shapes.applyAt
#print axioms Ordered.shapeDependencies
#print axioms Ordered.Sound.shapeTerms
#print axioms Ordered.CheckedAt.project
#print axioms Ordered.run_sound

end InOrder

namespace OrderedShapeBounds

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def block : Shapes.Block := ⟨q.owner, Γ, .interval, face i, base⟩

private def diagnostic {L : UniverseLimits} (history : PointReplay.History)
    (cmds : List (Ordered.Command L)) : Option Ordered.Error :=
  match Ordered.run history cmds with
  | .ok _ => none
  | .error e => some e

-- The family's generated ordinary and modal names share the declaration namespace
-- with point, cube-field, indexed and path declarations, in either order.
private def pointBlock (ctor : String) : Ordered.Command limits := .declare
  ⟨⟨name "OtherPoint", 0, false, [⟨ctor, [], ⟨[], none⟩⟩]⟩, [], [[]]⟩
private def cubeBlock (ctor : String) : Ordered.Command limits := .declareCubes
  ⟨name "Box", ctor, [.op]⟩
private def indexBlock (ctor : String) : Ordered.Command limits := .declareIndexed
  ⟨name "Tag", ctor, [], .unitType, .unit⟩
private def pathBlock (path : String) : Ordered.Command limits :=
  let endpoint := PathData.Term.app (.point 0) .nil
  .declarePath ⟨⟨⟨name "Circle", 0, false, [⟨"anchor", [], ⟨[], none⟩⟩]⟩,
    [], path, [], name "Circle", [], 1, endpoint, endpoint⟩, []⟩

private def installed := Ordered.Command.declareShape (L := limits) block
private def coexists (cmd : Ordered.Command limits) (expected : Bool) :=
  (diagnostic [] [cmd, installed]).isNone == expected &&
    (diagnostic [] [installed, cmd]).isNone == expected
#guard coexists (pointBlock "vertex") true && coexists (pointBlock "point") false
#guard coexists (cubeBlock "box") true && coexists (cubeBlock "rec-b-Shape") false
#guard coexists (indexBlock "tag") true && coexists (indexBlock "ind-sharp-Shape") false
#guard coexists (pathBlock "loop") true && coexists (pathBlock "ind-Shape") false

-- Generated names can collide even with distinct family and constructor names.
private def generated (family : String) : Ordered.Command limits := .declareCubes
  ⟨name family, "field", [.op]⟩
#guard coexists (generated "sharp-Other") true && coexists (generated "sharp-Shape") false

private def earlier (n : String) := submit (decl n (.isContext Γ)) base
#guard diagnostic [earlier "other"] [installed] = none
#guard diagnostic [earlier "rec-op-Shape"] [installed] = some (.shape .declaration)

private def contextUse : DeclarationUse := ⟨(decl "context" (.isContext Γ)).key, .isContext Γ⟩
#guard diagnostic [] [installed] = none
#guard diagnostic (L := limits) [] [.declareShape {block with
  contextProof := .ref (.external ⟨.postulate, contextUse⟩)}] = some (.shape .context)
#guard diagnostic (L := {limits with height := 1}) [] [.declareShape block] =
  some (.shape .declaration)

-- The judgments mention no level variables. Both keys must still match every
-- entry of the finite valuation and the exact stack height.
private def instanceAt (d : DeclarationInstance) (vs : List Nat) (height := 2) :=
  {d with
    signature := {d.signature with arity := vs.length}
    instanceData := {d.instanceData with values := vs, height := height}}
private def finite : UniverseLimits := ⟨2, fun i => if i == 0 then 0 else 1, 2⟩
private def atBounds (fInst mInst : DeclarationInstance) :=
  let request := {q with family := fInst.key, method := mInst.key}
  diagnostic (L := finite) [submit fInst formed, submit mInst typed]
    [.declareShape block, .useShape ⟨request, false, result.instanceData.judgment⟩]

#guard atBounds (instanceAt F [0, 1]) (instanceAt m [0, 1]) = none
#guard atBounds (instanceAt F [0, 0]) (instanceAt m [0, 1]) = some (.shape .family)
#guard atBounds (instanceAt F [0, 1]) (instanceAt m [0, 0]) = some (.shape .method)
#guard atBounds (instanceAt F [0, 1] 3) (instanceAt m [0, 1]) = some (.shape .family)
#guard atBounds (instanceAt F [0, 1]) (instanceAt m [0, 1] 3) = some (.shape .method)

end OrderedShapeBounds


#print axioms Patterns.Guarded.checkSpine
#print axioms ShapeMatch.derive
#print axioms ShapeMatch.plan
#print axioms Rule.references
#print axioms checker
#print axioms run_sound
#print axioms closed_sound

end ShapeMatchTests
