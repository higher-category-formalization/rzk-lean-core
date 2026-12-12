import RzkCore.PathFamily

open RzkCore RzkCore.FullVerify RzkCore.PathData

namespace PathFamilyTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def initial : Locked.Prefix L := ⟨[], []⟩
private def origin (n : String) : DeclarationId :=
  ⟨"local", "test", "tests/paths/family-two.rzk", [], n⟩
private def base : Term := .app (.point 0) .nil
private def loop : Signature :=
  ⟨⟨origin "D", 2, false, [⟨"base", [], ⟨[0, 1], none⟩⟩]⟩, [⟨0, 1⟩], "loop", [],
    origin "D", [0, 1, 2], 1, base, base⟩
private def join : Signature :=
  {loop with path := "join", fields := [.self], right := .var 0}
private def turn : Signature :=
  {loop with path := "turn", fields := [.param 1]}
private def block (s : Signature) : Paths.Block :=
  ⟨s, [.compute .induction (equation (generic s) .induction),
       .compute .recursion (equation (generic s) .recursion)]⟩
private def family (s : Signature) : Paths.Family := ⟨block loop, [block join, block s]⟩
private def install := Paths.Family.install initial
private def single (s : Signature) := Paths.install initial [] (block s)

#guard install [] ⟨block loop, []⟩ = single loop
#guard install [] (family turn) = some [loop, join, turn]
#guard (family turn).names = ["D", "ind-D", "rec-D", "loop", "compute-ind-D-loop",
  "compute-rec-D-loop", "base", "join", "compute-ind-D-join", "compute-rec-D-join",
  "turn", "compute-ind-D-turn", "compute-rec-D-turn"]

-- Last block fails independently, or proposes a sibling's exact law.
#guard install [] (family {turn with right := .var 0}) = none
#guard install [] (family {turn with params := [1, 0, 2]}) = none
#guard install [] ⟨block loop, [block join, ⟨turn, (block join).ascriptions⟩]⟩ = none
#guard install [] ⟨block loop, [block join, ⟨turn, [.reducePath .induction]⟩]⟩ = none

-- Each alternate declaration checks alone, but all paths in the family
-- must see the same maps, point telescope and fully qualified owner.
private def reversed : Signature := {turn with maps := [⟨1, 0⟩]}
private def renamed : Signature :=
  {turn with data := {turn.data with points := [⟨"begin", [], ⟨[0, 1], none⟩⟩]}}
private def revised : Signature :=
  let id := {turn.data.source with revision := "other"}
  {turn with data := {turn.data with source := id}, carrier := id}
#guard (single reversed).isSome && (single renamed).isSome && (single revised).isSome
#guard install [] (family reversed) = none
#guard install [] (family renamed) = none
#guard install [] (family revised) = none

-- No deduplication of a path with a sibling, shared head or generated name.
#guard install [] (family {turn with path := "join"}) = none
#guard install [] (family {turn with path := "rec-D"}) = none
#guard install [] (family {turn with path := "compute-ind-D-loop"}) = none
#guard install [] (family {turn with path := "compute-rec-D-join"}) = none
#guard install [] (family {turn with path := "compute-rec-D-unused"}) =
  some [loop, join, {turn with path := "compute-rec-D-unused"}]

private def earlier (n : String) : Signature :=
  {loop with
    data := {loop.data with source := origin "E", points := [⟨"start", [], ⟨[0, 1], none⟩⟩]}
    carrier := origin "E"
    path := n}
private def after (n : String) := (single (earlier n)).bind fun prior => install prior (family turn)
#guard after "compute-rec-D-turn" = none
#guard after "compute-rec-D-other" = some [loop, join, turn, earlier "compute-rec-D-other"]

#print axioms Paths.Family.installed
#print axioms Paths.Family.Installed.reserved
#print axioms Paths.Family.applyAll_sound
#print axioms Paths.Family.AppliedAll.witness

end PathFamilyTests
