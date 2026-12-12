import RzkCore.MixedGuards

open RzkCore.MixedInterval RzkCore.Modal

namespace RzkCore.FullVerify.Mixed
namespace Tests

private def x := Term.incl (.var 0)
private def y := Term.var 1
private def one (t : Term) := Formula.atom ⟨.eq, .aux, t, .top .aux⟩
private def p := one (.sup x y)
private def either := Formula.either (one x) (one y)
private def V : List Row := [fun i => i == 0, fun i => i == 1]
#guard p.holds V
#guard !either.holds V
#guard p.guard.holds V
#guard !either.guard.holds V
#guard (Formula.sharp either).holds V
private def arm (a : Formula) : Arm := ⟨a, a, .unit, .snd .same⟩
private def bad : Split :=
  ⟨[], [(.id,.two),(.id,.aux)], .id, p, .unitType,
    arm (one x), arm (one y), .rows [0,1], .same, none⟩
private def diagnostic (s : Split) :=
  match verify 2 s with
  | .error e => some e
  | .ok _ => none
#guard diagnostic bad = some (.split .coverage)
#guard diagnostic {bad with mode := .sharp} = some (.split .coverage)
#guard diagnostic {bad with premise := either, cover := .cases (.inl .same) (.inr .same)} = none
#guard diagnostic {bad with mode := .sharp, premise := one (.var 0)} = some .context
#guard diagnostic {bad with mode := .sharp, premise := one (.incl y)} = some .context
#guard diagnostic {bad with mode := .sharp, premise := one (.var 2)} = some .context

private def low := Formula.atom ⟨.le, .aux, .inf x y, x⟩
private def cover : Split :=
  {bad with premise := .top, left := arm low, right := arm .bot, cover := .inl (.rows [0,1])}
#guard diagnostic cover = none
#guard diagnostic {cover with mode := .op} = some .context
#guard diagnostic {cover with mode := .op, cubes := [(.flat,.two), (.op,.aux)]} = none

-- No choice of certificate can turn pointwise join into a uniform split.
example (c : Guard.Cert) : (verify 2 {bad with cover := c}).isOk = false := by
  cases e : (verify 2 {bad with cover := c}).isOk with
  | false => rfl
  | true =>
    have h := (verify_sound e).covered (V := V) (by intro h; contradiction) rfl
    rcases h with h|h <;> cases h.1

private def meet := Atom.mk .le ⟨.aux, .inf x y, x⟩
example (rows : List Row) : meet.guard.holds rows :=
  certified (Γ := [.two, .aux]) (Φ := []) (c := .le (.infL .refl)) rfl (by simp)

-- Local boundary conversion on the actual overlap.
private def dep : Telescope := [(.id, .var 1), (.id, .var 0), (.id, .univ 0)]
private def eqn : Boundary := ⟨.id, .var 0, .var 1, one x, one y⟩
private def localSplit : Split := {bad with
  locals := dep
  premise := either
  target := .var 2
  left := ⟨.top,.top,.var 0,.snd .same⟩
  right := ⟨.top,.top,.var 1,.snd .same⟩
  cover := .inl (.rows [0,1])
  agreement := .boundary (.fst (.fst .same))
  boundary := some eqn}
#guard diagnostic localSplit = none
#guard diagnostic {localSplit with boundary := none} = some (.split .overlap)
#guard diagnostic {localSplit with premise := p, agreement := .boundary (.fst (.fst (.rows [0,1])))} = some (.split .overlap)

-- Totality applies to directed coordinates only, even under sharp.
private def ord (k : Kind) (i j : Nat) :=
  Formula.atom ⟨.le, k, .var i, .var j⟩
private def total (k : Kind) : Split :=
  ⟨[], [(.id,k),(.id,k)], .sharp, .top, .unitType,
    arm (ord k 0 1), arm (ord k 1 0), .rows [0,1], .same, none⟩
#guard diagnostic (total .two) = none
#guard diagnostic (total .aux) = some (.split .coverage)
example (c : Guard.Cert) : (verify 2 {total .aux with cover := c}).isOk = false := by
  cases e : (verify 2 {total .aux with cover := c}).isOk with
  | false => rfl
  | true =>
    have v : Vertex (total .aux).cubes V := by
      constructor
      · intro i j hi
        cases i with
        | zero => contradiction
        | succ i => cases i <;> contradiction
      · intro i k hi
        cases i with
        | zero => simp [total] at hi
        | succ i => cases i <;> simp [total] at hi
    have h := (verify_sound e).vertex.coverage V v rfl
    cases h

private def ends (k : Kind) (m : Mode) : Split :=
  ⟨[], [(m,k)], .sharp, .top, .unitType, arm (endpoint k 0 false),
    arm (endpoint k 0 true), .rows [0], .same, none⟩
#guard diagnostic (ends .two .id) = some (.split .coverage)
#guard diagnostic (ends .aux .id) = some (.split .coverage)
#guard diagnostic (ends .two .flat) = none
#guard diagnostic (ends .aux .flat) = none
#guard diagnostic {ends .two .id with
  left := arm (.atom ⟨.eq,.aux,.bot .aux,x⟩)
  right := arm (.atom ⟨.eq,.aux,.top .aux,x⟩)} = some (.split .coverage)
private def discrete := Formula.either (endpoint .two 0 false) (endpoint .two 0 true)
#guard diagnostic {ends .two .id with
  mode := .id, left := arm (.sharp discrete)
  cover := .inl (.rows [0])} = some (.split .coverage)
#guard diagnostic {ends .two .id with
  left := ⟨.top, discrete, .unit, .rows [0]⟩
  cover := .inl (.rows [0])} = some (.split .left)

private def joinOK := {bad with mode := .sharp, left := arm p, cover := .inl .same}
#guard diagnostic joinOK = none
private def weakened := {joinOK.left with domain := either, available := .snd (.rows [0,1])}
#guard diagnostic {joinOK with left := weakened} = some (.split .left)
#guard diagnostic {joinOK with left := arm (one y), right := weakened, cover := .inr .same} =
  some (.split .right)
#guard diagnostic {joinOK with mode := .id, left := {weakened with domain := .sharp either}} =
  some (.split .left)
private def sharpBoundary := {localSplit with
  mode := .sharp
  boundary := some {eqn with stage := .sharp}
  agreement := .boundary (.fst (.fst (.rows [0,1])))}
#guard diagnostic {sharpBoundary with premise := p} = some (.split .overlap)
#guard diagnostic {sharpBoundary with agreement := .boundary (.fst (.fst .same))} = none

-- Even a proof assembled by hand cannot use a tag instead of an equation.
example : ¬Valid 2 {sharpBoundary with premise := p, agreement := .same} := by
  intro ok
  rcases ok.vertexOverlap (V := V) rfl with same|⟨b,present,_,_,_,h⟩
  · cases same
  · cases Option.some.inj present
    rcases h with l|r <;> contradiction

-- A local sharp hypothesis is introduced *after* the enclosing lock.
private def mix := Formula.atom ⟨.eq,.aux,.sup y x,.bot .aux⟩
private def tip := endpoint .two 0 false
private def recover := {bad with
  premise := mix
  left := arm mix
  right := arm tip
  cover := .inl (.rows [0,1])}
#guard diagnostic recover = none
#guard diagnostic {recover with premise := .sharp mix} = some (.split .coverage)
#guard diagnostic {recover with
  premise := .both .top (.sharp mix)
  cover := .inl (.snd (.rows [0,1]))} = some (.split .coverage)
#guard diagnostic {recover with premise := .sharp .bot} = some (.split .coverage)

private def useFace (m : Mode) (f : Formula) : Split :=
  {bad with
    mode := m
    cubes := [(.flat,.two),(.flat,.aux)]
    premise := .top
    left := arm .top
    right := ⟨f,tip,.unit,.snd (.rows [0])⟩
    cover := .inl .same}

private def agreeFace (m : Mode) (f : Formula) : Split :=
  {useFace m f with
    locals := [(.flat,.var 1),(.flat,.var 0),(.flat,.univ 0)]
    target := .var 2
    left := ⟨.top,.top,.var 1,.snd .same⟩
    right := ⟨f,.top,.var 0,.fst .same⟩
    agreement := .boundary (.snd (.inl (.rows [0])))
    boundary := some ⟨m,.var 1,.var 0,tip,endpoint .aux 1 false⟩}

#guard [Mode.id,.sharp,.flat,.op].all fun m =>
  diagnostic (useFace m tip) == none &&
  diagnostic (useFace m (.sharp tip)) == some (.split .right) &&
  diagnostic (agreeFace m tip) == none &&
  diagnostic (agreeFace m (.sharp tip)) == some (.split .overlap)

#print axioms Formula.weaken
#print axioms Valid.vertexOverlap
#print axioms verify
#print axioms certified
#print axioms test_bit
#print axioms sorted
#print axioms Atom.holds
#print axioms Formula.exact
#print axioms Formula.scoped
#print axioms verify_sound
#print axioms Valid.covered
#print axioms Valid.overlap

end Tests

end RzkCore.FullVerify.Mixed
