import RzkCore.ModalElimination

open RzkCore RzkCore.Modal RzkCore.Modal.Match

namespace ModalMatchTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def idOf (n : String) : DeclarationId :=
  ⟨"fixture", "resolved", "modal", [], n⟩
private def atD : PointData.Target := ⟨[], none⟩
private def source (name : String) (ps : List PointData.Point) :=
  PointData.check L ⟨idOf name, 0, false, ps⟩ []
private def natData := (source "Nat"
  [⟨"zero", [], atD⟩, ⟨"suc", [.child atD], atD⟩]).get (by rfl)
private def choice := (source "Choice"
  [⟨"left", [], atD⟩, ⟨"right", [], atD⟩]).get (by rfl)
private def pairData := (source "Pair"
  [⟨"mk", [.nat, .nat], atD⟩]).get (by rfl)

private def diagnostic {α} : Except Match.Error α → Option Match.Error
  | .ok _ => none
  | .error e => some e

private def q := Tm.var
private def pick : Input := ⟨q 0, .constant .unitType,
  [⟨"right", [], .unit⟩, ⟨"left", [], .unit⟩], .unitType⟩
private def src := Match.Source.points choice [[], []]
private def choose (m : Mode) (input := pick) :=
  diagnostic (compile src m [(m, q 2)] input)

example : choose .flat = none := rfl
example : choose .op = none := rfl
example : choose .sharp = some .coproduct := rfl
example : choose .id = some .ordinary := rfl
example : choose .flat {pick with arms := [pick.arms.head (by decide)]} = some .branches := rfl
example : choose .flat {pick with arms := [⟨"right", [], .unit⟩, ⟨"right", [], .unit⟩]} =
    some .branches := rfl
example : diagnostic (compile src .flat [(.id, q 2)] pick) = some .subject := rfl
example : diagnostic (compile (.points natData [[], [.id]]) .flat [(.flat, q 2)]
    {pick with arms := [⟨"zero", [], .unit⟩, ⟨"suc", [.flat, .flat], .unit⟩]}) =
    some .recursive := rfl
example : diagnostic (derive .op (.points pairData [[.id]])) = some .signature := rfl

-- Decl.hs forbids modal type fields even when flat would mask them.
example : diagnostic (derive .op (.points pairData [[.id,.op]])) = some .unsupported := rfl
example : diagnostic (derive .op (.points pairData [[.id,.id]])) = none := rfl

-- A sharp parameter, a term at Box A, and a branch that reboxes.
private def boxData := (PointData.check L ⟨idOf "Box", 1, false,
    [⟨"box", [.element 0], ⟨[0], none⟩⟩]⟩ []).get (by rfl)
private def onElement (ν : Mode) :=
  diagnostic (compile (.points boxData [[ν]]) .flat [(.flat, q 1)]
    ⟨q 0, .constant (q 3), [⟨"box", [.flat], q 0⟩], q 3⟩)
example : onElement .id = none := rfl
example : onElement .op = some .unsupported := rfl
example : onElement .flat = some .unsupported := rfl
example : onElement .sharp = some .unsupported := rfl

private def boxInput (ν : Mode) :=
  diagnostic (compile (.points boxData [[.id]]) .sharp [(.sharp, q 1)]
    ⟨q 0, .constant (.box .sharp (q 3)), [⟨"box", [.sharp], .intro ν (q 0)⟩],
      .box .sharp (q 3)⟩)
example : boxInput .sharp = none := rfl
example : boxInput .flat = some .body := rfl

-- sHoTT 76c5b0cb, 02-simplicial-type-theory, lines 645–652.
-- Fixed prefix point, Shape I TOP, I. The three local entries are
-- t : flat Shape, d : (x :flat I) → B (mod flat (point x)), B.
private def G : RzkCore.Context := ⟨[], [], []⟩
private theorem total : RealizedShape.Formation L G .interval .top :=
  RealizedShape.formation (.boundedContext rfl .nil) rfl
-- Real cube fields plain : 2 and op :_op 2. Only op can be
-- used by the plain consumer f after an opposite match.
private def cubeInput (m : Mode) (modes : List Mode) (t : Tm) :=
  diagnostic (compile (.cubes total "mk" [.id, .op]) m
    [(.id, .pi .id (q 3) .unitType), (m, q 1)]
    ⟨q 1, .constant .unitType, [⟨"mk", modes, .app .id (q 2) t⟩], .unitType⟩)
example : cubeInput .op [.op, .id] (q 0) = none := rfl
example : cubeInput .op [.op, .id] (q 1) = some .body := rfl
example : cubeInput .op [.op, .op] (q 0) = some .fields := rfl
example : cubeInput .flat [.flat, .flat] (q 1) = none := rfl
example : cubeInput .sharp [.sharp, .sharp] (q 0) = some .body := rfl

private def takeType (arg : Tm) := diagnostic (compile (.total total) .flat
  [(.id, .pi .id (.univ 0) .unitType), (.flat, q 1)]
  ⟨q 1, .constant .unitType, [⟨"point", [.flat], .app .id (q 1) arg⟩], .unitType⟩)
example : takeType .unitType = none := rfl
example : takeType (q 5) = some .layer := rfl
example : diagnostic (compile (.total total) .flat [(.flat, q 1)]
    ⟨q 0, .constant (q 3), [⟨"point", [.flat], q 0⟩], q 3⟩) = some .layer := rfl

private def locals : Telescope :=
  [(.id, .box .flat (q 3)),
   (.id, .pi .flat (q 3) (.app .id (q 1) (.intro .flat (.app .id (q 2) (q 0))))),
   (.id, .pi .id (.box .flat (q 1)) (.univ 0))]
private def shapeInd : LetInput :=
  ⟨q 0, .app .id (q 3) (q 0), [⟨"point", [.flat], .app .flat (q 3) (q 0)⟩],
    .app .id (q 2) (q 0)⟩
private def runShape (s : LetInput) := diagnostic (compileLet (.total total) .flat locals s)
example : runShape shapeInd = none := rfl
example : runShape {shapeInd with motive := .app .flat (q 3) (q 0)} = some .motive := rfl
example : runShape {shapeInd with value := q 1} = some .boxed := rfl
example : runShape {shapeInd with goal := .unitType} = some .result := rfl
example : runShape {shapeInd with arms := [⟨"point", [.flat], .app .id (q 3) (q 0)⟩]} =
    some .body := rfl
example : runShape {shapeInd with arms := [⟨"point", [.id], .app .flat (q 3) (q 0)⟩]} =
    some .fields := rfl
-- An independently well-sorted constant goal cannot replace B in the method.
example : runShape {shapeInd with motive := .unitType, goal := .unitType} = some .body := rfl

#print axioms Plan.formed_context
#print axioms LetPlan.inner_context
#print axioms compile
#print axioms compileLet

end ModalMatchTests
