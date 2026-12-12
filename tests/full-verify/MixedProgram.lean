import RzkCore.MixedReplay

open RzkCore.MixedInterval RzkCore.Modal

namespace RzkCore.FullVerify.Mixed
namespace ProgramTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def name (n : String) : DeclarationId := ⟨"repo", "sha", "module", [], n⟩
private def unitDecl (n : String) : DeclarationInstance :=
  ⟨name n, [], ⟨0, [], [], []⟩, ⟨[], 2, [], .hasType ⟨[], [], []⟩ .unit .unitType⟩⟩
private def first := unitDecl "first"
private def ordinary (n : String) : List (DeclarationSubmission Certificate) :=
  [⟨first, some ⟨.node .unit [.node (.core .base)], []⟩⟩,
   ⟨unitDecl n, some ⟨.ref (.earlier ⟨first.key, first.instanceData.judgment⟩), []⟩⟩]

private def result : PointData.Target := ⟨[], none⟩
private def choice : Locked.Block :=
  ⟨⟨name "Choice", 0, false, [⟨"left", [], result⟩, ⟨"right", [], result⟩]⟩, [], [[], []]⟩
private def single : Locked.Block :=
  ⟨⟨name "Single", 0, false, [⟨"pt", [], result⟩]⟩, [], [[]]⟩
private def choose (i : Nat) : Locked.Use :=
  ⟨i, name "Choice", .flat, [(.flat, .var 2)],
   ⟨.var 0, .constant .unitType, [⟨"right", [], .unit⟩, ⟨"left", [], .unit⟩], .unitType⟩⟩
private def sharpUse : Locked.Use :=
  ⟨0, name "Single", .sharp, [(.sharp, .var 1)],
   ⟨.var 0, .constant .unitType, [⟨"pt", [], .unit⟩], .unitType⟩⟩

-- The sharp row test sees an endpoint on each row. Uniform choice
-- at a vertex requires the flat binder here.
private def arm (φ : Formula) : Arm := ⟨φ, φ, .unit, .snd .same⟩
private def ends (m : Mode) : Split :=
  ⟨[], [(m, .aux)], .sharp, .top, .unitType, arm (endpoint .aux 0 false),
    arm (endpoint .aux 0 true), .rows [0], .same, none⟩

-- An equation between two local terms is available at either zero
-- face. On the overlap the mixed join being zero implies the first.
private def joinZero := Formula.atom ⟨.eq, .aux, .sup (.incl (.var 0)) (.var 1), .bot .aux⟩
private def overlap (φ : Formula) : Split :=
  ⟨[(.flat, .var 1), (.flat, .var 0), (.flat, .univ 0)],
   [(.id, .two), (.id, .aux)], .sharp, .top, .var 2,
   ⟨.top, .top, .var 1, .snd .same⟩, ⟨φ, .top, .var 0, .fst .same⟩, .inl .same,
   .boundary (.snd (.inl (.rows [0, 1]))),
   some ⟨.sharp, .var 1, .var 0, endpoint .two 0 false, endpoint .aux 1 false⟩⟩

private def program (a b : Split) (last : Nat := 1) : List Command :=
  [.declare choice, .use (choose 0), .split a, .declare single, .use sharpUse,
   .compare [] (.app .id (.lam .id .unitType (.var 0)) .unit) .unit .unitType,
   .split b, .use (choose last), .use (choose 1)]
private def good := program (ends .flat) (overlap joinZero)
private def inputs := ordinary "second"
private def diagnostic {α} : Except Locked.Error α → Option Locked.Error
  | .ok _ => none
  | .error e => some e

-- The ordinary history stays newest first. Generated lookups retain
-- source order and repeats even as Single shifts Choice to index one.
#guard (run L inputs good).toOption.map (fun (ds, deps) =>
    (ds.map (fun d => (d.declaration.key, d.dependencyClosure)), deps)) =
  some ([((unitDecl "second").key, [first.key]), (first.key, [])],
    [name "Choice", name "Single", name "Choice", name "Choice"])
#guard diagnostic (run L inputs (program (ends .flat) (overlap joinZero) 0)) = some .wrongSource
#guard diagnostic (run L (ordinary "rec-sharp-Single") good) = some .invalidBlock
#guard diagnostic (run L inputs.reverse good) = some .ordinary
#guard diagnostic (run L inputs (good ++ [.compare [] .unit .unit (.univ 0)])) = some .comparison

-- Each program still passes the locked replay of all lowered commands.
-- The first loses vertex coverage. In the second the local sharp face
-- cannot justify the plain boundary equation after weakening.
private def noVertex := program (ends .id) (overlap joinZero)
private def noLocal := program (ends .flat) (overlap (.sharp joinZero))
#guard (Locked.run L inputs (noVertex.map Command.lower)).isOk
#guard diagnostic (run L inputs noVertex) = some (.split .coverage)
#guard (Locked.run L inputs (noLocal.map Command.lower)).isOk
#guard diagnostic (run L inputs noLocal) = some (.split .overlap)

-- Lowering erases the sort of the zero constant. This comparison
-- still has the same guard but fails the source formula check.
private def wrongZero := Formula.atom ⟨.eq, .aux, .sup (.incl (.var 0)) (.var 1), .bot .two⟩
private def illSorted := program (ends .flat) (overlap wrongZero)
example : wrongZero.guard = joinZero.guard := rfl
#guard (Locked.run L inputs (illSorted.map Command.lower)).isOk
#guard diagnostic (run L inputs illSorted) = some .context

#print axioms run
#print axioms run_sound

end ProgramTests
end RzkCore.FullVerify.Mixed
