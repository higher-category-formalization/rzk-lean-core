import RzkCore.OrderedReplay

open RzkCore RzkCore.FullVerify RzkCore.Modal

namespace CubeFieldsTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def name (n : String) : DeclarationId := ⟨"repo", "sha", "module", [], n⟩
private def cube : CubeFields.Block := ⟨name "CubePair", "cube-pair", [.id, .op]⟩
private def single : CubeFields.Block := ⟨name "Single", "one", [.op]⟩
private def declare := Ordered.Command.declareCubes (L := L) cube
private def v := Tm.var

-- The local function is newest, then the scrutinee. The two fields
-- enter in declaration order. The opposite field therefore has index 0.
private def opUse (arg : Nat) (modes : List Mode := [.op, .id]) : Locked.Use :=
  ⟨0, cube.source, .op, [(.id, .pi .id (v 3) .unitType), (.op, v 1)],
    ⟨v 1, .constant .unitType,
     [⟨"cube-pair", modes, .app .id (v 2) (v arg)⟩], .unitType⟩⟩
private def flatUse : Locked.Use :=
  ⟨0, cube.source, .flat, [(.flat, .pi .id (v 3) (.pi .id (v 4) .unitType)), (.flat, v 1)],
    ⟨v 1, .constant (.box .flat .unitType), [⟨"cube-pair", [.flat, .flat],
      .intro .flat (.app .id (.app .id (v 2) (v 1)) (v 0))⟩], .box .flat .unitType⟩⟩
private def diag (cs : List (Ordered.Command L)) (inputs : PointReplay.History := []) :=
  match Ordered.run inputs cs with
  | .ok _ => none
  | .error e => some e
private def use (u : Locked.Use) := Ordered.Command.useCubes (L := L) u
#guard diag [declare, use (opUse 0)] = none
#guard diag [declare, use (opUse 1)] = some (.locked (.pattern .body))
#guard diag [declare, use (opUse 0 [.op, .op])] = some (.locked (.pattern .fields))
#guard diag [declare, use flatUse] = none
#guard diag [.declareCubes {cube with modes := [.id, .id]}, use (opUse 0)] =
  some (.locked (.pattern .fields))
#guard diag [use flatUse, declare] = some (.locked .missing)
#guard diag [declare, .declareCubes single, use flatUse] = some (.locked .wrongSource)
#guard diag [declare, .declareCubes single, use {flatUse with index := 1}] = none
#guard diag [declare, use {flatUse with family := {cube.source with revision := "other"}}] =
  some (.locked .wrongSource)
#guard diag [declare, .use flatUse] = some (.locked .missing)
#guard diag [declare, declare] = some (.locked .invalidBlock)
#guard diag [.declareCubes {cube with modes := []}] = some (.locked .invalidBlock)
#guard diag [.declareCubes {cube with constructorName := "ind-CubePair"}] =
  some (.locked .invalidBlock)
#guard (Ordered.run (L := {L with height := 1}) [] [.declareCubes cube]).isOk = false

-- Ordinary declarations, point signatures and cube signatures all
-- reserve names. A different slot type cannot hide a collision.
private def ordinary (n : String) : PointReplay.History :=
  let d : DeclarationInstance :=
    ⟨name n, [], ⟨0, [], [], []⟩, ⟨[], 2, [], .hasType ⟨[], [], []⟩ .unit .unitType⟩⟩
  [⟨d, some ⟨.node .unit [.node (.core .base)], []⟩⟩]
#guard diag [declare] (ordinary "rec-b-Spare") = none
#guard diag [declare] (ordinary "rec-b-CubePair") = some (.locked .invalidBlock)
#guard diag [declare] (ordinary "rec-sharp-CubePair") = some (.locked .invalidBlock)

private def point (ctor : String) : Locked.Block :=
  ⟨⟨name "Point", 0, false, [⟨ctor, [], ⟨[], none⟩⟩]⟩, [], [[]]⟩
private def conflict := point "ind-op-CubePair"
#guard diag [.declare conflict] = none
#guard diag [.declare conflict, declare] = some (.locked .invalidBlock)
#guard diag [declare, .declare conflict] = some .collision
#guard diag [declare, .declareCubes {single with constructorName := "rec-b-CubePair"}] =
  some (.locked .invalidBlock)

private def pointUse : Locked.Use :=
  ⟨0, name "Point", .sharp, [(.sharp, v 1)],
   ⟨v 0, .constant .unitType, [⟨"pt", [], .unit⟩], .unitType⟩⟩
private def mixed : List (Ordered.Command L) :=
  [declare, .declare (point "pt"), use flatUse, .use pointUse,
   .declareCubes single, use {opUse 0 with index := 1}, .use pointUse]
#guard (Ordered.run [] mixed).toOption.map (fun (_, rs) => Ordered.lookups mixed rs) =
  some [.cubes 0 cube.source .flat, .modal 0 (name "Point") .sharp,
    .cubes 1 cube.source .op, .modal 0 (name "Point") .sharp]

#print axioms CubeFields.installed
#print axioms CubeFields.applyAt
#print axioms Ordered.WithCubes.project
#print axioms Ordered.WithCubes.splits
#print axioms Ordered.cubeDependencies
#print axioms Ordered.modalDependencies
#print axioms Ordered.run_sound

end CubeFieldsTests
