import RzkCore.LockedReplay

open RzkCore RzkCore.Modal RzkCore.FullVerify.Locked

namespace LockedReplayTests

private def L (height := 2) : UniverseLimits := ⟨0, fun _ => 0, height⟩
private def diagnostic {α} : Except Error α → Option Error
  | .ok _ => none
  | .error e => some e
private def test (cs : List Command) (height := 2) :=
  diagnostic (run (L height) [] cs)
private def name (n : String) : DeclarationId := ⟨"repo","sha","module",[],n⟩
private def result : PointData.Target := ⟨[], none⟩
private def choice : Block :=
  ⟨⟨name "Choice", 0, false, [⟨"left", [], result⟩, ⟨"right", [], result⟩]⟩, [], [[],[]]⟩
private def natBlock : Block :=
  ⟨⟨name "Nat", 0, false,
    [⟨"zero", [], result⟩, ⟨"suc", [.child result], result⟩]⟩, [], [[],[.id]]⟩
private def choose : Use :=
  ⟨0, name "Choice", .flat, [(.flat, .var 2)],
   ⟨.var 0, .constant .unitType,
    [⟨"right",[],.unit⟩,⟨"left",[],.unit⟩], .unitType⟩⟩
private def recUse : Use :=
  {choose with family := name "Nat", input := {choose.input with
    arms := [⟨"zero",[],.unit⟩,⟨"suc",[.flat,.flat],.unit⟩]}}
private def chain : List Command :=
  [.declare choice, .use choose, .declare natBlock, .use {choose with index := 1}]
#guard ((run (L 2) [] chain).toOption.map Prod.snd) = some [name "Choice", name "Choice"]
#guard test [.declare natBlock, .use recUse] = some (.pattern .recursive)
#guard test [.declare choice, .use choose] = none
#guard test [.declare choice, .use {choose with mode := .sharp}] = some (.pattern .coproduct)
#guard test [.declare choice, .declare natBlock, .use choose] = some .wrongSource
#guard test [.use choose, .declare choice] = some .missing
#guard test [.declare choice, .declare choice] = some .invalidBlock
#guard test [.declare {choice with modes := [[]]}] = some .invalidBlock
#guard test [.declare {natBlock with modes := [[],[.op]]}] = some .invalidBlock
#guard test [.declare choice] 1 = some .invalidBlock

-- A small result with an over-height universe in a discarded argument.
private def hidden : Tm := .app .id (.lam .id (.univ 1) .unit) (.univ 0)
private def hiddenUse := {choose with input := {choose.input with
  arms := [⟨"left",[],hidden⟩,⟨"right",[],.unit⟩]}}
#guard test [.declare choice, .use hiddenUse] 3 = none
#guard test [.declare choice, .use hiddenUse] 2 = some .height
#guard test [.compare [] hidden .unit .unitType] 3 = none
#guard test [.compare [] hidden .unit .unitType] 2 = some .comparison
#guard test [.compare [(.flat,.univ 1)] .unit .unit .unitType] 2 = some .comparison
#guard test [.compare [(.flat,.univ 1)] .unit .unit .unitType] 3 = none

-- The inferred compound type needs a further classifier even when
-- every explicit universe in the result fits.
private def k := Tm.lam .flat .unitType (.univ 0)
private def K := Tm.pi .flat .unitType (.univ 1)
private def box := Tm.intro .op (.univ 0)
private def Box := Tm.box .op (.univ 1)
#guard compareAt 2 [] (.univ 0) (.univ 0) (.univ 1)
#guard !compareAt 2 [] k k K
#guard compareAt 3 [] k k K
#guard !compareAt 2 [] box box Box
#guard compareAt 3 [] box box Box
#guard !compareAt 2 [] (.app .flat k .unit) (.univ 0) (.univ 1)
#guard compareAt 3 [] (.app .flat k .unit) (.univ 0) (.univ 1)

private def lo := Guard.atom .aux (.eq (.coord 0 false) .zero)
private def hi := Guard.atom .aux (.eq (.coord 0 false) .one)
private def outer := Guard.sharp (.either lo hi)
private def union := Guard.either (.sharp lo) (.sharp hi)
private def arms : Cases.Split :=
  ⟨⟨.sharp lo, .sharp lo, .unit, .snd .same⟩,
   ⟨.sharp hi, .sharp hi, .unit, .snd .same⟩, .rows [0], .same⟩
private def bad : Split := ⟨[], [(.id,.aux)], .id, outer, .unitType, arms, none⟩
private def good := {bad with premise := union, arms := {arms with cover := .cases (.inl .same) (.inr .same)}}
#guard test [.split bad] = some (.split .coverage)
#guard test [.split {bad with mode := .sharp}] = none
#guard test [.split good] = none
#guard test [.split {good with arms := {good.arms with left := {arms.left with term := hidden}, right := {arms.right with term := hidden}}}] 2 = some .height

-- The two local variables agree only on the two specified faces. The
-- split covers trivially, so the failing check is exactly the overlap.
private def tel : Telescope := [(.id, .var 1), (.id, .var 0), (.id, .univ 0)]
private def equation : Cases.Boundary := ⟨.id, .var 0, .var 1, .sharp lo, .sharp hi⟩
private def localArms (c : Guard.Cert) : Cases.Split :=
  ⟨⟨.top, .top, .var 0, .snd .same⟩, ⟨.top, .top, .var 1, .snd .same⟩,
    .inl (.rows [0]), .boundary (.fst (.fst c))⟩
private def onFaces : Split :=
  ⟨tel, [(.id, .aux)], .id, union, .var 2, localArms .same, some equation⟩
#guard test [.split onFaces] = none
#guard test [.split {onFaces with boundary := none}] = some (.split .overlap)
#guard test [.split {onFaces with premise := outer, arms := localArms (.rows [0])}] =
  some (.split .overlap)
#guard test [.split {onFaces with boundary := some {equation with stage := .sharp}}] =
  some (.split .overlap)

-- Generated names are checked against the verified ordinary prefix.
private def D (n : String) : DeclarationSubmission FullVerify.Certificate :=
  ⟨⟨name n, [], ⟨0,[],[],[]⟩, ⟨[],2,[],.hasType ⟨[],[],[]⟩ .unit .unitType⟩⟩,
    some ⟨.node .unit [.node (.core .base)], []⟩⟩
#guard diagnostic (run (L 2) [D "rec-Choice"] chain) = some .invalidBlock
#guard diagnostic (run (L 2) [D "other"] chain) = none
#guard diagnostic (run (L 2) [{D "other" with certificate := none}] chain) = some .ordinary

private def single (n ctor : String) : Block :=
  ⟨⟨name n, 0, false, [⟨ctor, [], result⟩]⟩, [], [[]]⟩
private def S := single "S" "pt"
private def sharpUse : Use :=
  ⟨0, name "S", .sharp, [(.sharp, .var 1)],
    ⟨.var 0, .constant .unitType, [⟨"pt", [], .unit⟩], .unitType⟩⟩
private def prior (n : String) :=
  diagnostic (run (L 2) [D n] [.declare S, .use sharpUse])
#guard prior "ind-sharp-S" = some .invalidBlock
#guard prior "rec-sharp-S" = some .invalidBlock
#guard prior "ind-spare-S" = none
#guard test [.declare (single "S" "ind-sharp-S")] = some .invalidBlock
#guard test [.declare S, .declare (single "Other" "rec-sharp-S")] = some .invalidBlock
#guard test [.declare (single "Other" "ind-sharp-S"), .declare S] = some .invalidBlock
#guard diagnostic (run (L 2) [D "rec-sharp-Choice"] [.declare choice]) = none
private def loop := {natBlock with signature := {natBlock.signature with
    points := [⟨"suc", [.child result], result⟩]}, modes := [[.id]]}
#guard diagnostic (run (L 2) [D "rec-sharp-Nat", D "rec-op-Nat"] [.declare loop]) = none

#print axioms audit_sound
#print axioms Safe.formation
#print axioms Safe.availableType
#print axioms Safe.bound
#print axioms context_sound
#print axioms compare_sound
#print axioms installed
#print axioms applyAt
#print axioms splitAt
#print axioms run_sound

end LockedReplayTests
