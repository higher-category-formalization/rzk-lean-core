import RzkCore.OrderedReplay

open RzkCore RzkCore.FullVerify RzkCore.Modal

namespace OrderedIndexTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 3⟩
private def name (n : String) : DeclarationId := ⟨"repo", "sha", "module", [], n⟩
private def tagged : IndexedModal.Block := ⟨name "Tagged", "tagged", [], .unitType, .unit⟩
private def another := {tagged with source := name "Tag2", constructorName := "tag2"}
private def request : IndexedModal.Use :=
  ⟨0, tagged.source, .flat, [(.flat, .app .id (.var 1) .unit)], .unit, .var 0,
   .lam .flat .unitType (.lam .flat (.app .id (.var 3) (.var 0)) (.box .flat .unitType)),
   [⟨"tagged", [], .intro .flat .unit⟩], .box .flat .unitType⟩

private def diag (cs : List (Ordered.Command L)) :=
  match Ordered.run [] cs with
  | .ok _ => none
  | .error e => some e
private def put := Ordered.Command.declareIndexed (L := L) tagged
private def get := Ordered.Command.useIndexed (L := L) request
#guard diag [put, get] = none
#guard diag [get, put] = some (.locked .missing)
#guard diag [put, .declareIndexed another, get] = some (.locked .wrongSource)
#guard diag [put, .declareIndexed another, .useIndexed {request with index := 1}] = none
#guard diag [put, .useIndexed {request with family := {tagged.source with revision := "wrong"}}] =
  some (.locked .wrongSource)
#guard diag [put, put] = some (.locked .invalidBlock)
#guard diag [put, .useIndexed {request with arms := []}] = some (.locked (.pattern .branches))

private def cubes (ctor : String) : CubeFields.Block := ⟨name "Box", ctor, [.op]⟩
private def point (ctor : String) : Locked.Block :=
  ⟨⟨name "Point", 0, false, [⟨ctor, [], ⟨[], none⟩⟩]⟩, [], [[]]⟩
private def cubeClash := Ordered.Command.declareCubes (L := L) (cubes "ind-sharp-Tagged")
private def pointClash := Ordered.Command.declare (L := L) (point "rec-b-Tagged")
#guard diag [cubeClash, pointClash] = none
#guard diag [cubeClash, put] = some .collision
#guard diag [put, cubeClash] = some .collision
#guard diag [pointClash, put] = some (.locked .invalidBlock)
#guard diag [put, pointClash] = some .collision

private def cubeUse : Locked.Use :=
  ⟨0, name "Box", .op, [(.op, .var 1)],
    ⟨.var 0, .constant .unitType, [⟨"box", [.id], .unit⟩], .unitType⟩⟩
private def pointUse : Locked.Use :=
  ⟨0, name "Point", .sharp, [(.sharp, .var 1)],
    ⟨.var 0, .constant .unitType, [⟨"pt", [], .unit⟩], .unitType⟩⟩
private def mixed : List (Ordered.Command L) :=
  [.declare (point "pt"), put, .declareCubes (cubes "box"), get, .use pointUse,
   .declareIndexed another, .useCubes cubeUse, .useIndexed {request with index := 1}]
#guard (Ordered.run [] mixed).toOption.map (fun (_, rs) => Ordered.lookups mixed rs) =
  some [.indexed 0 tagged.source .flat .unit, .modal 0 (name "Point") .sharp,
    .cubes 0 (name "Box") .op, .indexed 1 tagged.source .flat .unit]

-- Parameters in the installed prefix specialize the family at A and
-- its origin. The use quantifies over another endpoint and a path to it.
-- In the local context the slots are path, end, here, Route, origin, A.
private def route : IndexedModal.Block :=
  ⟨name "Route", "here", [.var 0, .univ 0], .var 1, .var 0⟩
private def pathAt (f x : Nat) : Tm := .app .id (.var f) (.var x)
private def copyRoute (m : Mode) : IndexedModal.Use :=
  ⟨0, route.source, m, [(m, pathAt 2 0), (m, .var 3)], .var 1, .var 0,
    .lam m (.var 5) (.lam m (pathAt 4 0) (.box m (pathAt 5 1))),
    [⟨"here", [], .intro m (.var 2)⟩], .box m (pathAt 3 1)⟩
private def evaluate (u : IndexedModal.Use) := diag [.declareIndexed route, .useIndexed u]
private def sharp := copyRoute .sharp
private def flat := copyRoute .flat
#guard evaluate sharp = none
#guard evaluate flat = none
#guard evaluate {sharp with subject := .var 2} = some (.locked (.pattern .subject))
#guard evaluate {sharp with argument := .var 4} = some (.locked (.pattern .subject))
#guard evaluate {sharp with motive := .lam .sharp (.var 5) (.lam .sharp (pathAt 4 5) (.box .sharp (pathAt 5 1)))} =
    some (.locked (.pattern .motive))
#guard evaluate {sharp with arms := [⟨"here", [], .intro .sharp (.var 0)⟩]} =
  some (.locked (.pattern .body))
#guard evaluate {sharp with goal := .box .sharp (pathAt 3 4)} =
  some (.locked (.pattern .result))
#guard evaluate {flat with arms := [⟨"here", [], .intro .flat (.var 0)⟩]} =
  some (.locked (.pattern .body))
#guard evaluate {flat with goal := .box .flat (pathAt 3 4)} =
  some (.locked (.pattern .result))

#print axioms Ordered.indexedDependencies
#print axioms Ordered.CheckedAt.project
#print axioms Ordered.CheckedAt.splits
#print axioms Ordered.run_sound

end OrderedIndexTests
