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

-- The second field of mk becomes accessible without a lock at op · op.
private def pairInput (m : Mode) (modes : List Mode) (t : Tm) :=
  diagnostic (compile (.points pairData [[.id, .op]]) m [(m, q 1)]
    ⟨q 0, .constant (q 3), [⟨"mk", modes, t⟩], q 3⟩)
example : pairInput .op [.op, .id] (q 0) = none := rfl
example : pairInput .op [.op, .id] (q 1) = some .body := rfl
example : pairInput .op [.op, .op] (q 0) = some .fields := rfl
example : pairInput .flat [.flat, .flat] (q 1) = none := rfl
example : pairInput .sharp [.sharp, .sharp] (q 0) = some .body := rfl

-- A sharp parameter, a term at Box A, and a branch that reboxes.
private def boxData := (PointData.check L ⟨idOf "Box", 1, false,
    [⟨"box", [.element 0], ⟨[0], none⟩⟩]⟩ []).get (by rfl)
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
