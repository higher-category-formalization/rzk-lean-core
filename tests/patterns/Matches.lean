import RzkCore.PointReplay

open RzkCore RzkCore.Patterns RzkCore.PointData

namespace PatternTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def idOf (n : String) : DeclarationId :=
  ⟨"fixture", "resolved", "tests/patterns/positive.rzk", [], n⟩
private def atN (n : Index) : Target := ⟨[], some n⟩
private def tree : Signature :=
  ⟨idOf "tree", 0, true, [
    ⟨"tip", [.nat], atN (.var 0)⟩,
    ⟨"graft", [.nat, .child (atN (.var 0)), .nat, .equal (.var 0) (.var 2),
      .child (atN (.var 1))], atN (.var 4)⟩]⟩
private def D := (PointData.check L tree []).get (by rfl)
private def P : Parameters D := fun _ => Unit
private def leaf (n : Nat) : Tree P n :=
  Tree.node (P := P) ⟨0, by decide⟩ ⟨n, ()⟩ (fun i => nomatch i)
private def node (n : Nat) (a b : Tree P n) : Tree P n :=
  Tree.node (P := P) ⟨1, by decide⟩ ⟨n, (), n, ⟨rfl⟩, (), ()⟩ fun i =>
    match i with
    | none => a
    | some none => b
    | some (some j) => nomatch j
private def inputTree := node 2 (leaf 2) (node 2 (leaf 2) (leaf 2))

-- An actual dependent branch. Right height observes the second
-- hypothesis, the equality at the output index uses the first.
private def C : Motive P := fun i t => (Nat × PLift (i = i)) × PLift (t = t)
private def tip : Tag D := ⟨0, by decide⟩
private def graft : Tag D := ⟨1, by decide⟩
private def tipMethod : Method P C tip := fun _ _ => ⟨⟨0, ⟨rfl⟩⟩, ⟨rfl⟩⟩
private def graftMethod : Method P C graft := fun _ w =>
  ⟨⟨(w (some none)).2.1.1 + 1, (w none).2.1.2⟩, ⟨rfl⟩⟩
private def scope : Prefix P where
  unique := by decide
  subject := "t"
  indexName := "n"
  separate := by decide
  index := (2 : Nat)
  value := inputTree
  familyName := idOf "C"
  family := .dependent C
  prior key :=
    if key = idOf "at-tip" then some ⟨tip, tipMethod⟩
    else if key = idOf "at-graft" then some ⟨graft, graftMethod⟩
    else none
  distinct := rfl

private def span (n : Nat) : Span := ⟨n, n+1⟩
private def applyAll (n : String) (xs : List String) :=
  xs.foldl (fun f x => Source.Surface.app f (.localName x)) (.imported (idOf n))
private def fields := ["i", "p", "hp", "j", "e", "q", "hq"]
private def g : Arm :=
  ⟨span 20, idOf "tree", "graft", fields, span 32, applyAll "at-graft" fields⟩
private def t : Arm :=
  ⟨span 50, idOf "tree", "tip", ["i"], span 55, applyAll "at-tip" ["i"]⟩
private def explicit : Match :=
  ⟨span 0, span 6, span 12, .id, idOf "tree", .localName "t", some (.imported (idOf "C")),
    none, [g,t]⟩
private def inferred : Match :=
  {explicit with into := none, expected := some (.app
    (.app (.imported (idOf "C")) (.localName "n")) (.localName "t")), arms := [t,g]}

private def issue {α : Type} : Except Error α → Option Error
  | .ok _ => none
  | .error err => some err

private def checkMatch (s : Match) := issue (elaborateMatch s (.ordinary scope))

example : checkMatch explicit = none := rfl
example : checkMatch inferred = some ⟨span 12, .motive⟩ := rfl

private def height (s : Match) : Option Nat :=
  match compile scope s with
  | .ok r => some r.value.1.1
  | .error _ => none

example : height explicit = some 2 := rfl
example : height {inferred with into := explicit.into} = some 2 := rfl
example : checkMatch {explicit with arms := [g,t,{t with site := span 91}]} =
    some ⟨span 91, .duplicate⟩ := rfl
example : checkMatch {explicit with arms := [t]} = some ⟨span 0, .missing⟩ := rfl
example : checkMatch {explicit with arms := [{g with owner := idOf "other"},t]} =
    some ⟨span 20, .foreign⟩ := rfl
example : checkMatch {explicit with arms := [{g with constructor := "fork"},t]} =
    some ⟨span 20, .foreign⟩ := rfl
example : checkMatch {explicit with arms := [{g with names := fields.drop 1},t]} =
    some ⟨span 20, .arity⟩ := rfl

private def swapped := {g with body := applyAll "at-graft" ["i","p","hq","j","e","q","hp"]}
example : checkMatch {explicit with arms := [swapped,t]} = some ⟨span 32, .argument⟩ := rfl
example : checkMatch {explicit with arms := [{g with body := applyAll "at-tip" fields},t]} =
    some ⟨span 32, .method⟩ := rfl
example : checkMatch {explicit with into := none} = some ⟨span 12, .motive⟩ := rfl
example : checkMatch {explicit with into := some (.imported (idOf "wrong"))} =
    some ⟨span 12, .motive⟩ := rfl
example : checkMatch {explicit with expected := some (.localName "junk")} =
    some ⟨span 12, .motive⟩ := rfl
example : checkMatch {explicit with subject := .localName "p"} = some ⟨span 6, .subject⟩ := rfl
example : checkMatch {explicit with mode := .sharp} = some ⟨span 0, .unsupported⟩ := rfl

-- A fixed result that mentions neither n nor t selects rec-tree.
private def recScope : Prefix P where
  unique := by decide
  subject := "t"
  indexName := "n"
  separate := by decide
  index := (2 : Nat)
  value := inputTree
  familyName := idOf "R"
  family := .constant Nat
  prior key :=
    if key = idOf "at-tip" then some ⟨tip, fun _ _ => (0 : Nat)⟩
    else if key = idOf "at-graft" then
      some ⟨graft, fun _ w => Nat.succ (Nat.add (w none).2 (w (some none)).2)⟩
    else none
  distinct := rfl

private def recMatch := {inferred with expected := some (.imported (idOf "R"))}
example : plan recScope recMatch = some (.recursion, .imported (idOf "R")) := rfl
private def count : Option Nat :=
  match compile recScope recMatch with
  | .ok r => some r.value
  | .error _ => none
example : count = some 2 := rfl
example : checkMatch recMatch = some ⟨span 12, .motive⟩ := rfl

-- In an unindexed family the scrutinee itself can be abstracted.
private def bit : Signature :=
  ⟨idOf "bit", 0, false, [⟨"lo", [], ⟨[], none⟩⟩, ⟨"hi", [], ⟨[], none⟩⟩]⟩
private def K := (PointData.check L bit []).get (by rfl)
private def Q : Parameters K := fun _ => Unit
private def lo : Tag K := ⟨0, by decide⟩
private def hi : Tag K := ⟨1, by decide⟩
private def bitScope : Prefix Q where
  unique := by decide
  subject := "t"
  indexName := ""
  separate := by decide
  index := ()
  value := Tree.node (P := Q) hi () (fun i => nomatch i)
  familyName := idOf "F"
  family := .dependent fun _ x => Nat × PLift (x = x)
  prior key :=
    if key = idOf "u" then some ⟨lo, fun _ _ => (3, ⟨rfl⟩)⟩
    else if key = idOf "v" then some ⟨hi, fun _ _ => (7, ⟨rfl⟩)⟩
    else none
  distinct := rfl
private def inferredBit : Match :=
  {inferred with
    owner := idOf "bit"
    expected := some (.app (.imported (idOf "F")) (.localName "t"))
    arms := [⟨span 35, idOf "bit", "hi", [], span 36, .imported (idOf "v")⟩,
      ⟨span 41, idOf "bit", "lo", [], span 42, .imported (idOf "u")⟩]}
private def computeBit : Option Nat :=
  match compile bitScope inferredBit with
  | .ok r => some r.value.1
  | .error _ => none
example : computeBit = some 7 := rfl

namespace Programs

open FullVerify FullVerify.PointReplay

private def ordinary (n : String) : DeclarationInstance :=
  ⟨idOf n, [], ⟨0, [], [], []⟩, ⟨[], 2, [], .hasType ⟨[], [], []⟩ .unit .unitType⟩⟩
private def first := ordinary "first"
private def firstUse : DeclarationUse := ⟨first.key, first.instanceData.judgment⟩
private def history (n : String) : History :=
  [⟨first, some ⟨.node .unit [.node (.core .base)], []⟩⟩,
   ⟨ordinary n, some ⟨.ref (.earlier firstUse), []⟩⟩]
private def ind := tree.eliminator .induction
private def recEntry := tree.eliminator .recursion
private def replay (n : String) (e := ind) (s := explicit) :=
  PointReplay.run (history n) scope e s
private def summary (s : Match) :=
  (replay "next" ind s).map fun r =>
    (r.ordinary.map fun j => j.footprint.proofDeps.declarations,
      r.motive, r.methods, r.value.1.1)

-- The constructor order is tip, graft. Both arm orders compute the
-- right height and retain the ordinary prefix's earlier reference.
#guard summary explicit = some ([[firstUse], []], idOf "C", [idOf "at-tip", idOf "at-graft"], 2)
#guard summary {explicit with arms := [t,g]} = summary explicit
#guard (replay "next" ind inferred).isNone
#guard (replay "next" ind {explicit with arms := [swapped,t]}).isNone
#guard (replay "next" ind {explicit with arms := [t]}).isNone
#guard (replay "next" recEntry).isNone
#guard (replay "next" {ind with methods := ind.methods.reverse}).isNone
#guard (replay "next" {ind with source := idOf "other"}).isNone
#guard (replay "next" {ind with level := .succ .zero}).isNone
#guard (PointReplay.run (history "next").reverse scope ind explicit).isNone
#guard (replay "tree").isNone
#guard (replay "graft").isNone
#guard (replay "ind-tree").isNone
#guard (replay "C").isNone
#guard (replay "at-graft").isNone
-- Recursive signatures have ordinary eliminators only.
#guard (replay "ind-b-tree").isSome

#guard (PointReplay.run [] recScope recEntry recMatch).map (fun r => (r.value : Nat)) = some 2
#guard (PointReplay.run [] recScope ind recMatch).isNone
#guard (PointReplay.run [] bitScope (bit.eliminator .induction) inferredBit).map
  (fun r => (r.methods, r.value.1)) = some ([idOf "u", idOf "v"], 7)
#guard (PointReplay.run (history "ind-b-bit") bitScope (bit.eliminator .induction)
  inferredBit).isNone

#print axioms PointReplay.symbols_iff
#print axioms PointReplay.run_sound
#print axioms PointReplay.Accepted.exact
#print axioms PointReplay.Accepted.compute
#print axioms PointReplay.Accepted.permute

end Programs

private def circle : PathData.Signature :=
  ⟨⟨idOf "circle", 0, false, [⟨"base", [], ⟨[], none⟩⟩]⟩, [], "loop", [],
    idOf "circle", [], 1, .app (.point 0) .nil, .app (.point 0) .nil⟩
private def hit : Resolved L :=
  .higher (env := ⟨[], []⟩) circle (PathData.check_sound rfl)
example : issue (elaborateMatch {explicit with owner := idOf "circle"} hit) =
    some ⟨span 0, .explicitPath⟩ := rfl

private def G : Context := ⟨[], [], []⟩
private theorem ctx : CheckedContext L G := .boundedContext rfl .nil
private theorem total : RealizedShape.Formation L G .interval .top :=
  RealizedShape.formation ctx rfl
private theorem ext : CheckedContext L (G.withCubeGuard .interval .top) :=
  .boundedContext rfl .nil
private def shape : Guarded.Inputs total :=
  ⟨idOf "Shape", "t", .point ⟨.zero, .zero, .topIntro⟩, idOf "C", idOf "point-at",
    by decide, ⟨.unitType, .unit, .unitForm ext total.small, .unitIntro ext total.small⟩⟩
private def pt : Arm :=
  ⟨span 22, idOf "Shape", "point", ["i"], span 34, applyAll "point-at" ["i"]⟩
private def shaped := {explicit with owner := idOf "Shape", arms := [pt]}
example : issue (elaborateMatch shaped (.shape shape)) = none := rfl
example : issue (elaborateMatch {shaped with arms := [{pt with names := []}]} (.shape shape)) =
    some ⟨span 22, .arity⟩ := rfl

-- A parsed local p : Unit × Unit × Unit. The tuple binder discards
-- the first Unit and interprets z as snd p, y as snd (fst p).
private def triple : Expr := .sigma (.sigma .unitType .unitType) .unitType
private def env : Source.Environment := ⟨G.withTerm triple, ["p"], [], [], 2⟩
private theorem allowed : L.Allows (.max .zero .zero) := ⟨⟨trivial, trivial⟩, by decide⟩
private theorem valid : env.Valid := by
  have ty := Derivable.unitForm ctx total.small
  have d := Derivable.extendContext ctx ty rfl
  have u := Derivable.unitForm d total.small
  have pair := Derivable.sigmaForm ty u allowed
  have e := Derivable.extendContext ctx pair rfl
  have all := Derivable.sigmaForm pair (Derivable.unitForm e total.small)
    ⟨⟨⟨trivial, trivial⟩, trivial⟩, by decide⟩
  exact ⟨.extendContext ctx all rfl, rfl, by simp [env], by simp [env]⟩

private def b : Patterns.Binder :=
  ⟨span 3, .localName "p", tuple (span 4) (.unit (span 5)) (.bind (span 6) "y")
    [.bind (span 7) "z"], span 8, .localName "z"⟩
private def projected (binder : Patterns.Binder) : Option Expr :=
  match expand valid binder with
  | .ok r => some r.value.term
  | .error _ => none
example : projected b = some (.snd (.var 0)) := rfl
example : projected {b with body := .localName "y"} = some (.snd (.fst (.var 0))) := rfl
example : issue (expand valid {b with pattern := .unit (span 42)}) =
    some ⟨span 42, .unit⟩ := rfl
example : issue (expand valid {b with pattern := .pair (span 1) (.bind (span 2) "a") (.bind (span 3) "a")}) = some ⟨span 3, .name⟩ := rfl
example : issue (expand valid {b with body := .localName "unbound"}) =
    some ⟨span 8, .source⟩ := rfl

end PatternTests


#print axioms RzkCore.Patterns.scope_subst
#print axioms RzkCore.Patterns.dispatch_eq
#print axioms RzkCore.Patterns.expansion_subst
#print axioms RzkCore.Patterns.unit_pattern
#print axioms RzkCore.Patterns.pair_pattern
#print axioms RzkCore.Patterns.Compiled.compute
#print axioms RzkCore.Patterns.arm_unique
#print axioms RzkCore.Patterns.Compiled.coverage
#print axioms RzkCore.Patterns.head_apply
#print axioms RzkCore.Patterns.Selection.symbol_eq
#print axioms RzkCore.Patterns.Compiled.permute
#print axioms RzkCore.Patterns.Guarded.Applied.checked
#print axioms RzkCore.verifyTopeCert_sound
