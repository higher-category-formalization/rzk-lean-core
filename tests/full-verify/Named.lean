import RzkCore.OrderedReplay

open RzkCore RzkCore.Modal RzkCore.FullVerify

namespace NamedTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def Γ : RzkCore.Context := ⟨[], [], [(.id, .var 0), (.id, .univ .zero)]⟩
private def goal : Judgment := .hasType Γ (.refl (.var 0)) (.id (.var 1) (.var 0) (.var 0))
private def decl (name : String) (j : Judgment) (height := 2) : DeclarationInstance :=
  ⟨⟨"local", "named", "tests/modal/named-flat.rzk", [], name⟩, [],
   ⟨0, [], [], []⟩, ⟨[], height, [], j⟩⟩
private def source := decl "named-refl" goal
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def base := core .base
private def U := Expr.univ .zero
private def ty := core (.extend U (.succ .zero)) [base, core (.universe .zero) [base]]
private def ctx :=
  core (.extend (.var 0) .zero) [ty, core (.decode (.var 0) .zero) [core (.var 0 U) [ty]]]
private def point := core (.var 0 (.var 0)) [ctx]
private def carrier := core (.decode (.var 1) .zero) [core (.var 1 U) [ctx]]
private def reflProof := core (.refl (.var 1) (.var 0) .zero) [carrier, point]
private def history := [submit source reflProof]

private def x := Tm.var 0
private def y := Tm.var 1
private def z := Tm.var 2
private def params := [x, Tm.univ 0]
private def locals (m : Mode) : Telescope := [(m, x), (.flat, .univ 0)]
private def good : Named.Use := ⟨useOf source, params, .refl y x, .identity y x x,
    locals .flat, .flat, [x, y], .refl y x, .identity y x x⟩
private def hidden := {good with locals := locals .id}
private def wrongResult := {good with result := Tm.identity y y x}
private def check (u : Named.Use) (inputs := history) (limits := L) :=
  match FullVerify.run [] inputs with
  | none => some Named.Error.context
  | some ds =>
    match Named.applyAt limits ds u with
    | .error e => some e
    | .ok _ => none

#guard check good = none
#guard check hidden = some .arguments
#guard check wrongResult = some .result
#guard check {hidden with mode := .id} = none
#guard check {good with args := [y, x]} = some .arguments
#guard check {good with args := [y]} = some .arguments
#guard check {good with args := [x, x, y]} = some .arguments

-- A shifted carrier and a neutral application replace the two parameters.
-- Both candidate endpoints are available at the target stage.
private def D := Tm.var 3
private def call := Tm.app .id x z
private def under (m : Mode) : Telescope :=
  [(m, .pi .id z D), (.flat, y), (.flat, x), (.flat, .univ 0)]
private def shifted := {good with
  locals := under .flat
  args := [call, D]
  term := Tm.refl D call
  result := Tm.identity D call call}
#guard check shifted = none
#guard check {shifted with locals := under .id} = some .arguments
#guard check {shifted with result := Tm.identity D y y} = some .result
#guard check {shifted with term := Tm.refl D y, result := Tm.identity D y y} = some .result
#guard check {shifted with args := [call, .unitType]} = some .arguments

-- The source stays ordinary even when its arguments are modal.
private def boxed := Tm.box .flat y
private def image := Tm.intro .flat x
private def modal := {good with
  mode := .id
  args := [image, boxed]
  term := Tm.refl boxed image
  result := Tm.identity boxed image image}
#guard check modal = none
#guard check {modal with locals := locals .id} = some .arguments

-- The ordinary projection drops the carrier on refl. Neither a modal
-- annotation nor an ordinary but mistyped annotation can hide in it.
#guard check {good with body := .refl (.box .flat y) x} = some .ordinary
#guard check {good with body := .refl .unitType x} = some .source
#guard check {good with body := .refl y y} = some .ordinary
#guard check {good with params := [Tm.unitType, Tm.univ 0]} = some .ordinary
#guard Named.projectTerm (.pair .id .unitType (.box .id .unitType) .unit .unit) = none
#guard Named.projectTerm (.pair .flat .unitType .unitType .unit .unit) = none
#guard Named.projectTerm (.lam .id .unitType (.app .op x x)) = none
#guard Named.projectTerm (.pair .id .unitType .unitType .unit .unit) = some (.pair .unit .unit)

-- Qualification, judgment, height and the entire valuation are part
-- of lookup, including unused parameters.
private def other := {source with source := {source.source with revision := "other"}}
private def pointDecl := decl "named-refl" (.hasType Γ (.var 0) (.var 1))
#guard check good [] = some .missing
#guard check good [submit other reflProof] = some .missing
#guard check {good with source := useOf other} [submit other reflProof] = none
#guard check good [submit pointDecl point] = some .missing
#guard check good history {L with height := 3} = some .missing
#guard check good history {L with arity := 1} = some .missing

-- A variable discarded by the definition must still be accessible.
-- A discarded high intermediate in the argument must fit the height.
private def constant (h : Nat) := decl "ignore"
  (.hasType ⟨[], [], [(.id, .unitType)]⟩ .unit .unitType) h
private def constProof := Proof.node .unit
  [core (.extend .unitType .zero) [base, Proof.node .unitType [base]]]
private def ignoreAt (h : Nat) (m : Mode) (a : Tm) : Named.Use :=
  ⟨useOf (constant h), [.unitType], .unit, .unitType,
    [(m, .unitType)], .flat, [a], .unit, .unitType⟩
private def discarded (h : Nat) (m : Mode) (a : Tm) :=
  check (ignoreAt h m a) [submit (constant h) constProof] {L with height := h}
private def high := Tm.app .id (.lam .id (.univ 1) .unit) (.univ 0)
#guard discarded 2 .flat x = none
#guard discarded 2 .id x = some .arguments
#guard discarded 3 .id high = none
#guard discarded 2 .id high = some .arguments

example {u ds} (accepted : ∃ p, Named.applyAt L ds u = .ok p)
    (ordinary : FullVerify.run [] history = some ds) :
    Derivable (Shapes.bounds L) u.source.expected ∧
    ∃ Δ, build u.locals = some Δ ∧ Has Δ (.intro u.mode u.term) (.box u.mode u.result) := by
  obtain ⟨p, _⟩ := accepted
  have valid := p.down.sound (closed_sound ordinary)
  obtain ⟨Γ, Δ, ok⟩ := valid.2
  exact ⟨valid.1, Δ, ok.targetBuilt, ok.intro⟩

#print axioms Named.Spine.admissible
#print axioms Named.At.typed
#print axioms Named.At.intro
#print axioms Named.Applied.sound
#print axioms Named.applyAt

-- Keep repeated named dependencies, even when the surrounding commands
-- disappear under the locked projection. The middle lookup uses a distinct
-- checked key. A malformed history fails before any use.
private def inputs := history ++ [submit (constant 2) constProof]
private def program (u : Named.Use) : List (Ordered.Command L) :=
  [.useNamed shifted, .compare [] .unit .unit .unitType,
   .useNamed (ignoreAt 2 .flat x), .useNamed u, .useNamed modal]
private def failure (u : Named.Use) (ds := inputs) :=
  match Ordered.run ds (program u) with
  | .ok _ => none
  | .error e => some e
#guard (Ordered.run inputs (program good)).toOption.map
  (fun (_, rs) => (Ordered.lookups (program good) rs).filterMap Ordered.Lookup.namedUse) =
    some [useOf source, useOf (constant 2), useOf source, useOf source]
#guard failure hidden = some (.named .arguments)
#guard failure wrongResult = some (.named .result)
#guard failure good history = some (.named .missing)
#guard failure good [submit source point] = some (.locked .ordinary)
#guard failure {good with source := useOf other} = some (.named .missing)
#guard failure (ignoreAt 2 .id x) = some (.named .arguments)

example {cs : List (Ordered.Command L)} {ds rs} {u : Named.Use}
    (ok : Ordered.run inputs cs = .ok (ds, rs)) (mem : Ordered.Command.useNamed u ∈ cs) :
    Derivable (Shapes.bounds L) u.source.expected ∧ Named.Valid L.height u :=
  (Ordered.run_sound ok).namedTerms u mem

#print axioms Ordered.namedDependencies
#print axioms Ordered.Sound.namedTerms
#print axioms Ordered.run_sound

-- The unboxed type lives at level zero. Its boxed classifier costs
-- another level, even though the body itself fits at height one.
#guard Locked.audit 1 Modal.empty .unitType
#guard !Locked.audit 1 Modal.empty (.intro .flat .unitType)
#guard Locked.audit 2 Modal.empty (.intro .flat .unitType)
#print axioms Named.At.introSafe_iff

end NamedTests
