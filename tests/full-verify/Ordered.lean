import RzkCore.OrderedReplay

open RzkCore RzkCore.PointData RzkCore.Patterns

namespace RzkCore.FullVerify.Ordered.Tests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def name (n : String) : DeclarationId := ⟨"repo", "sha", "module", [], n⟩
private def span (n : Nat) : Span := ⟨n, n+1⟩
private def diag (cs : List (Command L)) (inputs : PointReplay.History := []) : Option Error :=
  match run inputs cs with
  | .ok _ => none
  | .error e => some e

private def decl (n : String) (j := Judgment.hasType ⟨[],[],[]⟩ .unit .unitType) :
    DeclarationInstance := ⟨name n, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def first := decl "first"
private def second := decl "second"
private def third := decl "third" (.convTerm ⟨[],[],[]⟩ .unit .unit .unitType)
private def ref (d : DeclarationInstance) := DeclarationUse.mk d.key d.instanceData.judgment
private def history : PointReplay.History :=
  [⟨first, some ⟨.node .unit [.node (.core .base)], []⟩⟩,
   ⟨second, some ⟨.ref (.earlier (ref first)), []⟩⟩,
   ⟨third, some ⟨.node (.convTerm .unit .unitType) [.ref (.earlier (ref second))], []⟩⟩]

private def bit : Signature :=
  ⟨name "Bit", 0, false, [⟨"lo", [], ⟨[], none⟩⟩, ⟨"hi", [], ⟨[], none⟩⟩]⟩
private def block : Locked.Block := ⟨bit, [], [[], []]⟩
private def D := (PointData.check L bit []).get (by rfl)
private def P : Parameters D := fun _ => Unit
private def lo : Tag D := ⟨0, by decide⟩
private def hi : Tag D := ⟨1, by decide⟩
private def scope : Prefix P where
  unique := by decide
  subject := "x"
  indexName := ""
  separate := by decide
  index := ()
  value := Tree.node (P := P) hi () (fun i => nomatch i)
  familyName := name "F"
  family := .constant Nat
  prior key :=
    if key = name "low" then some ⟨lo, fun _ _ => (3 : Nat)⟩
    else if key = name "high" then some ⟨hi, fun _ _ => (7 : Nat)⟩
    else if key = name "ind-sharp-S" then some ⟨lo, fun _ _ => (4 : Nat)⟩
    else none
  distinct := rfl

private def arm (k body : String) : Arm :=
  ⟨span 3, name "Bit", k, [], span 4, .imported (name body)⟩
private def s : Match :=
  ⟨span 0, span 1, span 2, .id, name "Bit", .localName "x", none,
    some (.imported (name "F")), [arm "hi" "high", arm "lo" "low"]⟩
private def entry := bit.eliminator .recursion
private def ordinary (i : Nat) (a := s) (e := entry) : Command L := .match i scope e a
private def modal (i : Nat) : Locked.Use :=
  ⟨i, name "Bit", .flat, [(.flat, .var 2)],
   ⟨.var 0, .constant .unitType, [⟨"hi", [], .unit⟩, ⟨"lo", [], .unit⟩], .unitType⟩⟩
private def singleton : Locked.Block :=
  ⟨⟨name "S", 0, false, [⟨"pt", [], ⟨[], none⟩⟩]⟩, [], [[]]⟩
private def both : List (Command L) :=
  [.declare block, .use (modal 0), ordinary 0, .declare singleton, ordinary 1 {s with
    arms := s.arms.reverse}, .use (modal 1)]

-- Method symbols follow constructors, even for the reversed arm list.
private def point (slot : Nat) := Lookup.point slot entry (name "F") [name "low", name "high"]
#guard (run history both).toOption.map (fun (_, rs) => lookups both rs) =
  some [.modal 0 (name "Bit") .flat, point 0, point 1, .modal 1 (name "Bit") .flat]
private def values : Option (Nat × Nat) :=
  (run history both).toOption.map (fun (_, rs) => (rs.1.value, rs.2.1.value))
#guard values = some (7, 7)
#guard (run history both).toOption.map (fun (ds, _) => ds.map fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations,
      d.dependencyClosure)) =
  some [([], [ref second], [second.key, first.key]), ([ref first], [], [first.key]), ([], [], [])]
#guard (run history both).toOption.map (fun (_, rs) => key rs.1.entry) = some (name "rec-Bit")
#guard diag both history.reverse = some (.locked .ordinary)
#guard diag [.declare block, ordinary 0] = none
#guard diag [ordinary 0, .declare block] = some (.locked .missing)
#guard diag [.declare block, .declare singleton, ordinary 0] = some .signature
#guard diag [.declare block, .declare singleton, .use (modal 0)] = some (.locked .wrongSource)

#guard diag [.declare block, ordinary 0, .declare block] = some (.locked .invalidBlock)
#guard diag [.declare block, ordinary 0] [⟨decl "rec-Bit", history[0].certificate⟩] =
  some (.locked .invalidBlock)

-- Same source, same generated names and arities, different order.
private def switched := {block with signature := {bit with points := bit.points.reverse}}
#guard diag [.declare switched, .use (modal 0)] = none
#guard diag [.declare switched, ordinary 0] = some .signature
private def otherSource := {bit.source with revision := "other"}
#guard diag [.declare {block with signature := {bit with source := otherSource}}, ordinary 0] =
  some .signature
#guard diag [.declare block, ordinary 0 s {entry with source := otherSource}] = some .entry
#guard diag [.declare block, ordinary 0 s (bit.eliminator .induction)] = some .entry
#guard diag [.declare block, ordinary 0 s {entry with methods := entry.methods.reverse}] =
  some .entry
#guard diag [.declare block, ordinary 0 {s with expected := some (.imported (name "G"))}] =
  some (.pattern ⟨span 2, .motive⟩)
#guard diag [.declare block, ordinary 0 {s with arms := [arm "lo" "high", arm "hi" "low"]}] =
  some (.pattern ⟨span 4, .method⟩)
#guard diag [.declare block, .match 0 {scope with subject := "_", separate := by decide} entry
    {s with subject := .localName "_"}] = some .locals

-- This symbol is in the typed local table and fresh for Bit. A second
-- block reserves it at installation, even when the match uses Bit.
private def clash := {s with arms := [arm "lo" "ind-sharp-S", arm "hi" "high"]}
#guard diag [.declare block, ordinary 0 clash, .declare singleton] = none
#guard diag [.declare block, .declare singleton, ordinary 1 clash] = some .collision
#guard diag [.declare block, ordinary 0] [⟨decl "high", history[0].certificate⟩] =
  some .collision

-- Cube fields reserve generated names against ordinary local methods too.
private def cubeS : CubeFields.Block := ⟨name "S", "mkS", [.op]⟩
#guard diag [.declare block, .declareCubes cubeS, ordinary 0 clash] = some .collision
#guard diag [.declare block, .declareCubes cubeS, ordinary 0, .use (modal 0)] = none

private def indexS : IndexedModal.Block := ⟨name "S", "mkS", [], .unitType, .unit⟩
#guard diag [.declare block, .declareIndexed indexS, ordinary 0 clash] = some .collision
#guard diag [.declare block, .declareIndexed indexS, ordinary 0, .use (modal 0)] = none

-- Mixed source checks and bounded comparisons still apply between uses.
private def armAt (φ : Mixed.Formula) : Mixed.Arm := ⟨φ, φ, .unit, .snd .same⟩
private def ends (m : Modal.Mode) : Mixed.Split :=
  ⟨[], [(m, .aux)], .sharp, .top, .unitType, armAt (Mixed.endpoint .aux 0 false),
    armAt (Mixed.endpoint .aux 0 true), .rows [0], .same, none⟩
private def mixed (m : Modal.Mode) (A : Modal.Tm) : List (Command L) :=
  [.declare block, ordinary 0, .split ⟨ends m, .points [] [true]⟩,
    .compare [] .unit .unit A, .use (modal 0)]
#guard diag (mixed .flat .unitType) = none
#guard diag (mixed .id .unitType) = some (.locked (.split .coverage))
#guard diag (mixed .flat (.univ 0)) = some (.locked .comparison)

-- Binary source admission is stricter than raw guard validity.
private def site (p l r : Mixed.Formula) (cover : Modal.Guard.Cert) : Mixed.Split :=
  ⟨[], [(.id, .two)], .id, p, .unitType, armAt l, armAt r, cover, .same, none⟩
private def checkSite (a : Mixed.Split) (w : Mixed.GuardAdmission) :=
  diag [.split ⟨a, w⟩]
private def dead := site .top .bot .top (.inr .same)
#guard (Mixed.verify L.height dead).isOk
#guard checkSite dead (.points [] []) = some (.locked (.split .left))
#guard checkSite dead (.impossible .same) = some (.locked .context)
#guard checkSite (site .top .top .top (.inr .same)) (.points [] []) = none

-- Each proposed right point meets only one of the two requirements.
-- In particular [] is one all-false row, not an empty probe.
private def i0 := Mixed.endpoint .two 0 false
private def i1 := Mixed.endpoint .two 0 true
private def disjoint := site i0 i0 i1 (.inl .same)
#guard (Mixed.verify L.height disjoint).isOk
#guard checkSite disjoint (.points [] []) = some (.locked (.split .right))
#guard checkSite disjoint (.points [] [true]) = some (.locked (.split .right))
#guard checkSite (site i0 i0 .top (.inl .same)) (.points [] []) = none
private def alternatives := site (.either i0 i1) i0 i1 .same
#guard checkSite alternatives (.points [] [true]) = none
#guard checkSite alternatives (.points [] []) = some (.locked (.split .right))

-- Ambient contradiction exempts both faces, but does not excuse an
-- invalid coverage proof or let a hidden sharp supply the contradiction.
private def emptySite (p : Mixed.Formula) :=
  site (.both p .top) .bot .top (.snd (.inr .same))
#guard checkSite (emptySite .bot) (.impossible (.fst .same)) = none
#guard checkSite (emptySite .bot) (.points [] []) = some (.locked (.split .left))
#guard checkSite {emptySite .bot with cover := .same} (.impossible (.fst .same)) =
  some (.locked (.split .coverage))
#guard (Mixed.verify L.height (emptySite (.sharp .bot))).isOk
#guard checkSite (emptySite (.sharp .bot)) (.impossible (.fst .same)) = some (.locked .context)

example {a : Mixed.SourceSplit} {cs : List (Command L)} {ds rs}
    (ok : run [] cs = .ok (ds, rs)) (mem : Command.split a ∈ cs) :
    Mixed.Valid L.height a.raw ∧ a.admission.Valid a.raw := by
  have checked := (run_sound ok).ordered.splits a mem
  exact ⟨checked.guards, checked.admission⟩

#print axioms Mixed.SourceSplit.Valid.admitted
#print axioms Mixed.SourceSplit.verify
#print axioms Mixed.SourceSplit.verify_sound

-- Indexed recursion. The step uses its child's own induction hypothesis.
private def atN (n : Index) : Target := ⟨[], some n⟩
private def count : Signature := ⟨name "Count", 0, true,
  [⟨"zero", [], atN .zero⟩,
   ⟨"suc", [.nat, .child (atN (.var 0))], atN (.succ (.var 1))⟩]⟩
private def recBlock : Locked.Block := ⟨count, [], [[], [.id, .id]]⟩
private def K := (PointData.check L count []).get (by rfl)
private def Q : Parameters K := fun _ => Unit
private def z : Tag K := ⟨0, by decide⟩
private def next : Tag K := ⟨1, by decide⟩
private def zero : Tree Q (0 : Nat) := Tree.node (P := Q) z () (fun i => nomatch i)
private def succ (n : Nat) (t : Tree Q n) : Tree Q (n+1) :=
  Tree.node (P := Q) next ⟨n, (), ()⟩ fun
    | none => t
    | some j => nomatch j
private def C : Motive Q := fun i t => Nat × PLift (t = t) × PLift (i = i)
private def recScope : Prefix Q where
  unique := by decide
  subject := "x"
  indexName := "n"
  separate := by decide
  index := (2 : Nat)
  value := succ 1 (succ 0 zero)
  familyName := name "C"
  family := .dependent C
  prior key :=
    if key = name "base" then some ⟨z, fun _ _ => ⟨0, ⟨rfl⟩, ⟨rfl⟩⟩⟩
    else if key = name "step" then
      some ⟨next, fun _ w => ⟨(w none).2.1 + 1, ⟨rfl⟩, ⟨rfl⟩⟩⟩
    else none
  distinct := rfl
private def step : Arm := ⟨span 3, name "Count", "suc", ["n", "p", "ih"], span 4,
  .app (.app (.app (.imported (name "step")) (.localName "n")) (.localName "p"))
    (.localName "ih")⟩
private def base : Arm := ⟨span 5, name "Count", "zero", [], span 6, .imported (name "base")⟩
private def recMatch := {s with
  owner := name "Count", into := some (.imported (name "C")),
  expected := none, arms := [step, base]}
private def recProgram : List (Command L) :=
  [.declare recBlock, .match 0 recScope (count.eliminator .induction) recMatch]
private def recUse : Locked.Use :=
  {modal 0 with family := name "Count", input := {(modal 0).input with
    arms := [⟨"zero", [], .unit⟩, ⟨"suc", [.flat, .flat, .flat], .unit⟩]}}
#guard (run [] recProgram).toOption.map (fun (_, rs) => (rs.1.methods, rs.1.value.1)) =
  some ([name "base", name "step"], 2)
#guard (run [] recProgram).toOption.map (fun (_, rs) => key rs.1.entry) = some (name "ind-Count")
#guard diag (recProgram ++ [.use recUse]) = some (.locked (.pattern .recursive))

#print axioms modalDependencies
#print axioms matchAt
#print axioms Accepted.shared
#print axioms Accepted.reserved
#print axioms Accepted.exact
#print axioms Accepted.compute
#print axioms OrderedAt.project
#print axioms OrderedAt.splits
#print axioms run
#print axioms run_sound

end RzkCore.FullVerify.Ordered.Tests
