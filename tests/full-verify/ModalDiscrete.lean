import RzkCore.OrderedReplay

open RzkCore RzkCore.Modal RzkCore.FullVerify RzkCore.FullVerify.Mixed

namespace ModalDiscreteTests

-- A :_b U, a b :_b A, i :_b 2. Under op the left term is a, the right b.
private def good : DiscreteSplit :=
  ⟨[(.flat, .var 1), (.flat, .var 0), (.flat, .univ 0)],
    [(.flat, .two)], .op, 0, .two, false, .var 2, .var 1, .var 0⟩

private def diagnostic (s : DiscreteSplit) (h := 2) :=
  match DiscreteSplit.verify h s with
  | .error e => some e
  | .ok _ => none

#guard diagnostic good = none
#guard good.left ≠ good.right
#guard (good.arm false).term = .var 1
#guard (good.arm true).term = .var 0
private def reversed := {good with first := true}
#guard diagnostic reversed = none
#guard (reversed.arm false).face.holds [fun _ => true]
#guard (reversed.arm true).face.holds [fun _ => false]
#guard (reversed.arm false).term = good.left
#guard (reversed.arm true).term = good.right
#guard diagnostic {good with left := good.right, right := good.left} = none

-- Decoys on both sides of the selected flat slot, including one
-- readable nonflat coordinate of the same sort.
private def deeper := {good with
  cubes := [(.op, .two), (.flat, .two), (.flat, .aux)]
  index := 1}
private def aux := {deeper with index := 2, kind := .aux}
#guard diagnostic deeper = none
#guard diagnostic aux = none
#guard diagnostic {aux with first := true} = none
#guard diagnostic {deeper with index := 0} = some (.split .coverage)
#guard diagnostic {deeper with index := 2} = some (.split .coverage)
#guard diagnostic {deeper with index := 3} = some (.split .coverage)
#guard diagnostic {aux with index := 1} = some (.split .coverage)
#guard diagnostic {good with cubes := []} = some (.split .coverage)
#guard [Mode.id, .op, .flat, .sharp].all fun m =>
  diagnostic {good with mode := m} = none &&
    [Mode.id, .op, .sharp].all fun n =>
      diagnostic {good with mode := m, cubes := [(n, .two)]} = some (.split .coverage)

-- Keep a well-formed telescope but hide one arm at a time.
private def modes (a b A : Mode) :=
  {good with locals := [(b, .var 1), (a, .var 0), (A, .univ 0)]}
#guard diagnostic (modes .op .op .flat) = none
#guard diagnostic (modes .id .op .flat) = some (.split .left)
#guard diagnostic (modes .op .id .flat) = some (.split .right)
#guard diagnostic {modes .id .id .id with mode := .id} = none
#guard diagnostic (modes .id .id .id) = some (.split .formation)
#guard diagnostic (modes .flat .flat .id) = some .context
#guard diagnostic {good with left := .unit} = some (.split .left)
#guard diagnostic {good with right := .unit} = some (.split .right)
#guard diagnostic {good with target := .unitType} = some (.split .left)
#guard diagnostic {good with target := .unit} = some (.split .formation)
#guard diagnostic {good with left := .var 3} = some (.split .left)
#guard diagnostic {good with right := .var 3} = some (.split .right)

-- Perturb one family index without changing the family or its classifier.
private def fiber (p i : Nat) := Tm.app .id (.var p) (.intro .flat (.var i))
private def indexed := {good with
  locals := [(.flat, fiber 2 4), (.flat, fiber 1 2), (.flat, fiber 0 1),
    (.flat, .pi .id (.box .flat .unitType) (.univ 0)), (.flat, .unitType), (.flat, .unitType)]
  target := fiber 3 4, left := .var 2, right := .var 1}
#guard diagnostic indexed = none
#guard diagnostic {indexed with left := .var 0} = some (.split .left)
#guard diagnostic {indexed with right := .var 0} = some (.split .right)
#guard diagnostic {indexed with target := fiber 3 5} = some (.split .left)
#guard diagnostic {indexed with target := fiber 3 5, left := .var 0, right := .var 0} = none

-- A discarded argument exceeds the bound even when the result type fits.
private def large (i : Nat) := Tm.app .id (.lam .id (.univ 1) (.var (i+1))) (.univ 0)
#guard diagnostic good 1 = some .height
#guard [{good with left := large 1}, {good with right := large 0}].all fun s =>
  diagnostic s 3 = none && diagnostic s 2 = some .height
private def unused := {good with
  locals := (.flat, .univ 1) :: good.locals
  target := .var 3, left := .var 2, right := .var 1}
#guard diagnostic unused 3 = none
#guard diagnostic unused 2 = some .height

-- Opposite endpoints never overlap on a nonempty vertex. They both
-- hold on the empty probe, and neither holds on this unrestricted
-- two-row probe inside op.
private def varying : List Row := [fun _ => false, fun _ => true]
#guard (good.arm false).face.holds [] && (good.arm true).face.holds []
#guard !(good.arm false).face.holds varying && !(good.arm true).face.holds varying

example : ¬ Guard.Includes good.mode .top
    (.either (good.arm false).face.guard (good.arm true).face.guard) := by
  intro h
  have bad := h varying (by intro e; cases e) rfl
  cases bad

example : ¬ Vertex good.cubes varying := by
  intro v
  rcases v.flat 0 .two rfl with l | r
  · cases l
  · cases r

example : Vertex good.cubes [] := by
  constructor
  · intro i j _ _
    exact .inl rfl
  · intro i k _
    exact .inl rfl

-- The general split checker still enforces coverage on all inside
-- probes and structural agreement when there is no boundary.
private def ordinary (s : DiscreteSplit) :=
  let q : Split := ⟨s.locals, s.cubes, s.mode, .top, s.target,
    s.arm false, s.arm true, .rows [s.index], .same, none⟩
  match Mixed.verify 2 q with
  | .error e => some e
  | .ok _ => none

#guard ordinary good = some (.split .coverage)
#guard ordinary {good with mode := .sharp} = some (.split .overlap)
#guard ordinary {good with mode := .sharp, right := good.left} = none

#print axioms DiscreteSplit.Valid.access
#print axioms DiscreteSplit.Valid.typed
#print axioms DiscreteSplit.Valid.available
#print axioms DiscreteSplit.views
#print axioms DiscreteSplit.Valid.vertexCovered
#print axioms DiscreteSplit.Valid.covered
#print axioms DiscreteSplit.disjoint
#print axioms DiscreteSplit.vertexDisjoint
#print axioms DiscreteSplit.Valid.select
#print axioms DiscreteSplit.reachable
#print axioms DiscreteSplit.verify
#print axioms DiscreteSplit.verify_sound

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def program (s : DiscreteSplit) : List (Ordered.Command L) :=
  [.discrete aux, .discrete s, .discrete reversed, .compare [] .unit .unit .unitType]
private def result (s : DiscreteSplit) :=
  match Ordered.run [] (program s) with
  | .ok (_, rs) => Except.ok (Ordered.lookups (program s) rs)
  | .error e => Except.error e
private def failure (s : DiscreteSplit) :=
  match result s with
  | .ok _ => none
  | .error e => some e
#guard (result good).toOption = some []
#guard (result indexed).toOption = some []
#guard failure unused = some (.locked .height)
#guard failure {deeper with index := 0} = some (.locked (.split .coverage))
#guard failure {indexed with right := .var 0} = some (.locked (.split .right))

example {cs : List (Ordered.Command L)} {ds rs} {s : DiscreteSplit}
    (ok : Ordered.run [] cs = .ok (ds, rs)) (mem : Ordered.Command.discrete s ∈ cs) :
    DiscreteSplit.Valid L.height s :=
  Ordered.CheckedAt.discretes (Ordered.run_sound ok).ordered mem

#print axioms Ordered.CheckedAt.discretes
#print axioms Ordered.run_sound

end ModalDiscreteTests
