import RzkCore.OrderedReplay

open RzkCore RzkCore.FullVerify

namespace PathWitnessTests

private def origin (n : String) : DeclarationId :=
  ⟨"local", "test", "tests/paths/positive.rzk", [], n⟩
private def base : PathData.Term := .app (.point 0) .nil
private def circle : PathData.Signature :=
  ⟨⟨origin "circle", 0, false, [⟨"base", [], ⟨[], none⟩⟩]⟩, [], "loop", [],
    origin "circle", [], 1, base, base⟩

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def conversion (r : ConversionRule) (cs : List Proof) := core (.conversion r) cs
private def T := Expr.unitType
private def t := Expr.unit
private def U (c : Proof) := Proof.node .unitType [c]
private def u (c : Proof) := Proof.node .unit [c]
private def extend (c : Proof) := core (.extend T .zero) [c, U c]
private def pathBinder := Expr.id T t (.var 0)
private def binder (c : Proof) :=
  let d := extend c
  core (.id T t (.var 0) .zero) [U d, u d, core (.var 0 T) [d]]
private def withPath (c : Proof) := core (.extend pathBinder .zero) [extend c, binder c]

private def r := Expr.refl t
private def hr (c : Proof) := core (.refl T t .zero) [U c, u c]

-- Both branches are refl (f t). Transport refl (refl (f t)) along the outer
-- J computation in the first endpoint. No named law or local witness is used.
private def outerArgs (ctx familyProof anchor : Proof) :=
  [U ctx, u ctx, binder ctx, familyProof, anchor]

private def witness (family a A : Expr) (ctx familyProof anchor hA beta : Proof) :=
  let d := Expr.refl a
  let j := Expr.idElim T t family d t r
  let hj := core (.idElim T t family d t r .zero .zero)
    (outerArgs ctx familyProof anchor ++ [u ctx, hr ctx])
  let eq := conversion (.idCongr A A d j d d .zero)
    [core (.id A d d .zero) [hA, anchor, anchor], core (.id A j d .zero) [hA, hj, anchor],
     conversion (.typeRefl A .zero) [hA], conversion (.termSymm j d A) [beta],
     conversion (.termRefl d A) [anchor]]
  conversion (.transport (.refl d) (.id A d d) (.id A j d) .zero)
    [core (.refl A d .zero) [hA, anchor], eq]

namespace Recursion

private def Γ : Context := ⟨[], [], []⟩
private def ctx := core .base
private def f := Expr.lam T (.var 0)
private def a := Expr.app f t
private def A := Expr.id T a a
private def family := Expr.id T a (.app f (.var 1))
private def applyId (c : Proof) (x : Expr) (arg : Proof) :=
  let d := extend c
  let lam := core (.lam T T (.var 0) .zero .zero) [U c, U d, core (.var 0 T) [d]]
  core (.app T T f x) [lam, arg]
private def familyProof :=
  let d := withPath ctx
  core (.id T a (.app f (.var 1)) .zero)
    [U d, applyId d t (u d), applyId d (.var 1) (core (.var 1 T) [d])]
private def ha := applyId ctx t (u ctx)
private def hA := core (.id T a a .zero) [U ctx, ha, ha]
private def anchor := core (.refl T a .zero) [U ctx, ha]
private def q : PathStep :=
  ⟨circle, .recursion, PathData.equation (PathData.generic circle) .recursion,
   T, T, f, [], [], [t], [a], r, .refl a⟩
private def children :=
  [U ctx, u ctx, u ctx, hr ctx, familyProof, anchor, anchor, conversion (.typeRefl A .zero) [hA]]
private def term := Expr.refl (.refl a)
private def beta :=
  conversion (.idBeta T t family (.refl a) .zero .zero) (outerArgs ctx familyProof anchor)
private def evidence := witness family a A ctx familyProof anchor hA beta
private def badEvidence :=
  witness family a A ctx familyProof anchor hA (conversion (.termRefl (.refl a) A) [anchor])

#guard (checker L).verify (q.goal Γ) (.node (.pathLaw q) children)
#guard (checker L).verify (.hasType Γ term (q.inputs.law Γ.cubes)) evidence
#guard !(checker L).verify (.hasType Γ term (q.inputs.law Γ.cubes)) badEvidence

end Recursion

namespace Induction

-- i is the index of the family C. The section f is one binder newer.
private def C := Expr.pi T (.univ .zero)
private def fiber (i : Nat) (x : Expr) := Expr.app (.var i) x
private def F := Expr.pi T (fiber 1 (.var 0))
private def value (i : Nat) (x : Expr) := Expr.app (.var (i-1)) x
private def form (c : Proof) (i : Nat) (x : Expr) (h : Proof) :=
  core (.decode (fiber i x) .zero)
    [core (.app T (.univ .zero) (.var i) x) [core (.var i C) [c], h]]
private def applySection (c : Proof) (i : Nat) (x : Expr) (h : Proof) :=
  core (.app T (fiber (i+1) (.var 0)) (.var (i-1)) x) [core (.var (i-1) F) [c], h]

-- The inner J produces a function C t → C y. In its codomain the
-- endpoint y is under both the path and the function argument.
private def inner (i : Nat) := Expr.pi (fiber (i+2) t) (fiber (i+3) (.var 2))
private def ident (i : Nat) := Expr.lam (fiber i t) (.var 0)
private def action (i : Nat) (y p : Expr) := Expr.idElim T t (inner i) (ident i) y p
private def moved (i : Nat) (y p : Expr) := Expr.app (action i y p) (value i t)
private def relation (i : Nat) (y p : Expr) :=
  Expr.id (fiber i y) (moved i y p) (value i y)
private def motive (c : Proof) (i : Nat) :=
  let d := withPath c
  let dom := form d (i+2) t (u d)
  let e := core (.extend (fiber (i+2) t) .zero) [d, dom]
  core (.pi (fiber (i+2) t) (fiber (i+3) (.var 2)) .zero .zero .zero)
    [dom, form e (i+3) (.var 2) (core (.var 2 T) [e])]
private def identityArgs (c : Proof) (i : Nat) :=
  let dom := form c i t (u c)
  let d := core (.extend (fiber i t) .zero) [c, dom]
  [dom, form d (i+1) t (u d), core (.var 0 (fiber i t)) [d]]
private def innerArgs (c : Proof) (i : Nat) :=
  let lam := core (.lam (fiber i t) (fiber (i+1) t) (.var 0) .zero .zero) (identityArgs c i)
  [U c, u c, binder c, motive c i, lam]
private def formRelation (c : Proof) (i : Nat) (y p : Expr) (hy hp : Proof) :=
  let j := core (.idElim T t (inner i) (ident i) y p .zero .zero) (innerArgs c i ++ [hy, hp])
  let transport := core (.app (fiber i t) (fiber (i+1) (y.renameTerm Nat.succ))
    (action i y p) (value i t)) [j, applySection c i t (u c)]
  core (.id (fiber i y) (moved i y p) (value i y) .zero)
    [form c i y hy, transport, applySection c i y hy]


-- Only an arbitrary family C and its section f are in scope.
private def Γ : Context := ⟨[], [], [(.id, F), (.id, C)]⟩
private def ctx :=
  let b := core .base
  let k := Level.succ .zero
  let c := core (.extend C k) [b, core (.pi T (.univ .zero) .zero k k)
    [U b, core (.universe .zero) [extend b]]]
  let d := extend c
  core (.extend F .zero) [c, core (.pi T (fiber 1 (.var 0)) .zero .zero .zero)
    [U c, form d 1 (.var 0) (core (.var 0 T) [d])]]

private def B := fiber 1 t
private def a := value 1 t
private def hB := form ctx 1 t (u ctx)
private def ha := applySection ctx 1 t (u ctx)
private def A := relation 1 t r
private def hA := formRelation ctx 1 t r (u ctx) (hr ctx)

-- Transport in the varying fiber reduces by J-β followed by Π-β.
private def moveBeta :=
  let innerBeta :=
    conversion (.idBeta T t (inner 1) (ident 1) .zero .zero) (innerArgs ctx 1)
  let app := conversion (.appCongr B (fiber 2 t) (action 1 t r) (ident 1) a) [innerBeta, ha]
  let beta := conversion (.piBeta B (fiber 2 t) (.var 0) a .zero .zero)
    (identityArgs ctx 1 ++ [ha])
  conversion (.termTrans (moved 1 t r) (.app (ident 1) a) a B) [app, beta]
private def anchor :=
  let eq := conversion (.idCongr B B a (moved 1 t r) a a .zero)
    [core (.id B a a .zero) [hB, ha, ha], hA,
     conversion (.typeRefl B .zero) [hB], conversion (.termSymm (moved 1 t r) a B) [moveBeta],
     conversion (.termRefl a B) [ha]]
  conversion (.transport (.refl a) (.id B a a) A .zero) [core (.refl B a .zero) [hB, ha], eq]
private def family := relation 3 (.var 1) (.var 0)
private def familyProof :=
  let d := withPath ctx
  formRelation d 3 (.var 1) (.var 0) (core (.var 1 T) [d]) (core (.var 0 pathBinder) [d])
private def q : PathStep :=
  ⟨circle, .induction, PathData.equation (PathData.generic circle) .induction,
   T, .var 1, .var 0, [], [], [t], [a], r, .refl a⟩
private def children :=
  [U ctx, u ctx, u ctx, hr ctx, familyProof, anchor, anchor, conversion (.typeRefl A .zero) [hA]]
private def term := Expr.refl (.refl a)
private def beta :=
  conversion (.idBeta T t family (.refl a) .zero .zero) (outerArgs ctx familyProof anchor)
private def evidence := witness family a A ctx familyProof anchor hA beta
private def badEvidence :=
  witness family a A ctx familyProof anchor hA (conversion (.termRefl (.refl a) A) [anchor])

#guard (checker L).verify (q.goal Γ) (.node (.pathLaw q) children)
#guard (checker L).verify (.hasType Γ term (q.inputs.law Γ.cubes)) evidence
#guard !(checker L).verify (.hasType Γ term (q.inputs.law Γ.cubes)) badEvidence

end Induction

private def recUse : Paths.Use :=
  ⟨0, origin "compute-rec-circle-loop", Recursion.q, Recursion.Γ, Recursion.children,
    Recursion.term, Recursion.evidence⟩
private def indUse : Paths.Use :=
  ⟨0, origin "compute-ind-circle-loop", Induction.q, Induction.Γ, Induction.children,
    Induction.term, Induction.evidence⟩
private def diag (cs : List (Ordered.Command L)) :=
  match Ordered.run [] cs with
  | .ok _ => none
  | .error err => some err
private def declare (s : PathData.Signature) (ascriptions : List PathData.Request := []) :=
  Ordered.Command.declarePath (L := L) ⟨s, ascriptions⟩
private def block := declare circle [.compute .recursion Recursion.q.proposed,
  .eliminate .induction Induction.q.proposed.relation]
private def recCmd := Ordered.Command.usePath (L := L) recUse
private def indCmd := Ordered.Command.usePath (L := L) indUse

#guard diag [block, recCmd, indCmd] = none
#guard diag [recCmd, block] = some (.path .missing)
#guard diag [block, block] = some (.locked .invalidBlock)
#guard diag [declare circle [.reducePath .recursion]] = some (.locked .invalidBlock)
#guard diag [declare circle [.compute .induction Recursion.q.proposed]] = some (.locked .invalidBlock)
#guard diag [declare circle [.compute .recursion Recursion.q.proposed,
  .compute .recursion Recursion.q.proposed]] = some (.locked .invalidBlock)
#guard diag [block, .usePath {recUse with entry := indUse.entry}] = some (.path .entry)
#guard diag [block, .usePath {indUse with entry := {indUse.entry with revision := "other"}}] =
  some (.path .entry)
#guard diag [block, .usePath {recUse with step := {Recursion.q with
    proposed := Induction.q.proposed}}] = some (.path .equation)
#guard diag [block, .usePath {recUse with children := Recursion.children.take 7}] =
  some (.path .formation)
#guard diag [block, .usePath {recUse with evidence := Recursion.badEvidence}] =
  some (.path .witness)
#guard diag [block, .usePath {indUse with evidence := Induction.badEvidence}] =
  some (.path .witness)
#guard diag [block, .usePath {indUse with term := .unit}] = some (.path .witness)

private def second : PathData.Signature :=
  {circle with data := {circle.data with source := origin "Other", points := [⟨"start", [], ⟨[], none⟩⟩]}, carrier := origin "Other", path := "turn"}
#guard diag [block, declare second, indCmd] = some (.path .signature)
#guard diag [block, declare second, .usePath {indUse with index := 1}] = none
-- Same source, different installed path. The proof of the old equation still checks locally.
#guard diag [declare {circle with path := "changed"}, recCmd] = some (.path .signature)

private def point (n : String) := Ordered.Command.declare (L := L)
  ⟨⟨origin "Point", 0, false, [⟨n, [], ⟨[], none⟩⟩]⟩, [], [[]]⟩
private def cube := Ordered.Command.declareCubes (L := L)
  ⟨origin "Box", "compute-rec-circle-loop", [.op]⟩
private def idx := Ordered.Command.declareIndexed (L := L)
  ⟨origin "Tag", "compute-ind-circle-loop", [], .unitType, .unit⟩
#guard diag [point "loop", block] = some (.locked .invalidBlock)
#guard diag [block, point "loop"] = some .collision
#guard diag [cube, block] = some .collision
#guard diag [block, cube] = some .collision
#guard diag [idx, block] = some .collision
#guard diag [block, idx] = some .collision
-- Path families have ordinary eliminators only.
private def stream : List (Ordered.Command L) :=
  [point "ind-sharp-circle", block, recCmd, declare second,
   .usePath {indUse with index := 1}, .usePath {recUse with index := 1}]
#guard (Ordered.run [] stream).toOption.map (fun (_, rs) => Ordered.lookups stream rs) =
  some [.path 0 circle.data.source recUse.entry .recursion,
    .path 1 circle.data.source indUse.entry .induction,
    .path 1 circle.data.source recUse.entry .recursion]

-- Distinct family and path names can still form the same computation name.
private def rail (family pointName pathName : String) : PathData.Signature :=
  {circle with
    data := {circle.data with source := origin family, points := [⟨pointName, [], ⟨[], none⟩⟩]}
    carrier := origin family
    path := pathName}
private def mark := declare (rail "Mark" "anchor" "blue-line")
#guard diag [mark, declare (rail "Mark-blue" "pin" "line")] = some (.locked .invalidBlock)
#guard diag [mark, declare (rail "Mark-blue" "pin" "other")] = none

-- Even an exactly typed postulate cannot supply the local computation.
private def lawRef : DeclarationUse :=
  ⟨⟨recUse.entry, [], L.height, []⟩, .hasType recUse.ctx recUse.term recUse.target⟩
#guard diag [block, .usePath {recUse with evidence := .ref (.external ⟨.postulate, lawRef⟩)}] =
  some (.path .witness)
#guard diag [block, .usePath {recUse with evidence := .ref (.earlier lawRef)}] =
  some (.path .witness)

namespace Bundle

private def loop : PathData.Signature :=
  {circle with data := {circle.data with points := circle.data.points ++ [⟨"spare", [], ⟨[], none⟩⟩]}}
private def turn : PathData.Signature := {loop with path := "turn"}
private def pair : Paths.Family := ⟨⟨loop, []⟩, [⟨turn, []⟩]⟩
private def both := Paths.Family.applyAll (L := L) ⟨[], []⟩ [] pair
private def atPath (u : Paths.Use) (i : Nat) (s : PathData.Signature) : Paths.Use :=
  let q := {u.step with
    signature := s
    proposed := PathData.equation (PathData.generic s) u.step.mode
    points := [t, t]
    methods := u.step.methods ++ u.step.methods}
  {u with index := i, step := q, entry := {s.data.source with name := q.proposed.name}}
private def rec₀ := atPath recUse 0 loop
private def rec₁ := atPath recUse 1 turn
private def ind₀ := atPath indUse 0 loop
private def ind₁ := atPath indUse 1 turn

#guard both [rec₀, rec₁] = some [loop, turn]
#guard both [ind₀, ind₁] = some [loop, turn]
#guard both [] = none
#guard both [rec₀] = none
#guard both [rec₁, rec₀] = none
#guard both [rec₀, rec₀] = none
#guard both [rec₀, {rec₀ with index := 1}] = none
#guard both [rec₀, rec₁, rec₁] = none
#guard both [rec₀, ind₁] = none
#guard both [rec₀, {rec₁ with evidence := Recursion.badEvidence}] = none

-- Changing an unused point method leaves the individual law derivable.
-- The two uses no longer describe a single interpretation.
private def changed : Paths.Use :=
  {rec₁ with step := {rec₁.step with methods := [Recursion.a, t]}}
#guard (Paths.applyAt L [loop, turn] changed).toOption.isSome
#guard both [rec₀, changed] = none
#guard both [{rec₀ with step := {rec₀.step with methods := [Recursion.a, t]}}, changed] =
  some [loop, turn]

private def batch := Ordered.Command.declarePaths (L := L) pair
private def other := {second with path := "another"}
private def streamPair : List (Ordered.Command L) :=
  [batch, .usePath rec₀, .usePath rec₁, declare other,
   .usePath {ind₁ with index := 2}, .usePath {rec₀ with index := 1}]
#guard (Ordered.run [] streamPair).toOption.map (fun (_, rs) => Ordered.lookups streamPair rs) =
  some [.path 0 loop.data.source rec₀.entry .recursion,
    .path 1 turn.data.source rec₁.entry .recursion,
    .path 2 turn.data.source ind₁.entry .induction,
    .path 1 loop.data.source rec₀.entry .recursion]
#guard diag [batch, .usePath {rec₁ with index := 0}] = some (.path .signature)
#guard diag [batch, .usePath {rec₁ with entry := rec₀.entry}] = some (.path .entry)
#guard diag [batch, .usePath {rec₁ with evidence := Recursion.badEvidence}] = some (.path .witness)
#guard diag [batch, point "compute-rec-circle-turn"] = some .collision
#guard diag [point "compute-ind-circle-turn", batch] = some (.locked .invalidBlock)
#guard diag [batch, declare second] = some (.locked .invalidBlock)
#guard diag [batch, point "compute-rec-sharp-circle-turn"] = none
#print axioms Ordered.checkedFamily

end Bundle

#print axioms Paths.installed
#print axioms Paths.Applied.reserved
#print axioms Paths.Applied.derivable
#print axioms Ordered.pathDependencies
#print axioms Ordered.CheckedAt.pathTerms
#print axioms Ordered.CheckedAt.project
#print axioms Ordered.run_sound

end PathWitnessTests
