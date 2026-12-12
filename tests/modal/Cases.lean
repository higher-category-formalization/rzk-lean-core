import RzkCore.ModalElimination

open RzkCore RzkCore.Modal RzkCore.Modal.Cases

namespace ModalCaseTests

private def edge : Layer MixedInterval.Kind
  | 0 => some ⟨.id, .id, .aux⟩
  | _ => none
private def crisp : Layer MixedInterval.Kind
  | 0 | 1 => some ⟨.flat, .id, .aux⟩
  | _ => none
private def x := Point.coord 0 false
private def y := Point.coord 1 false
private def eq (i j : Point) := Guard.atom .aux (.eq i j)
private def lo := eq x .zero
private def hi := eq x .one
private def outer := Guard.sharp (.either lo hi)
private def union := Guard.either (.sharp lo) (.sharp hi)
private def rows := Guard.Cert.rows [0]
private def generic : List Row := [fun _ => false, fun _ => true]

example : outer.holds generic = true := rfl
example : union.holds generic = false := rfl
-- This rules out every certificate, including arbitrary split trees.
example (c : Guard.Cert) : Guard.verify edge .id outer union c = false := by
  cases h : Guard.verify edge .id outer union c with
  | false => rfl
  | true =>
    have bad := (Guard.verify_sound h).valid generic
      (by intro e; contradiction) rfl
    contradiction

example : Guard.recompute edge .sharp outer union rows = true := rfl
example : Guard.recompute edge .id outer union rows = false := rfl
example : Guard.Entails edge .id outer (.sharp union) :=
  Guard.transpose (c := rows) rfl
example : Guard.recompute crisp .id union outer rows = true := rfl
example : Guard.recompute crisp .flat lo lo rows = false := rfl
example : Guard.recompute crisp .op lo lo.inv .same = true := rfl
example : Guard.recompute edge .op lo lo.inv .same = true := rfl
example : Guard.recompute edge .op lo lo rows = false := rfl
private def line (m : Mode) : Layer MixedInterval.Kind
  | 0 => some ⟨m, .id, .two⟩
  | _ => none
private def flipped := Guard.atom .two (.eq x.flip .one)
private def normal := Guard.atom .two (.eq x .zero)
private def arms : Split :=
  ⟨⟨.top,.top,.unit,.snd .same⟩, ⟨flipped,flipped,.unit,.snd .same⟩, .inl .same, .same⟩
example : Cases.check none empty (line .flat) .id .top .unitType arms = none := rfl
example : Cases.check none empty (line .op) .id .top .unitType arms = none := rfl
example : Cases.check none empty (line .id) .id .top .unitType arms = some .coverage := rfl
example : Guard.verify (line .id) .id normal flipped rows = false := rfl
example : Guard.verify (line .flat) .id normal flipped rows = true := rfl
example : Guard.verify (line .op) .id flipped flipped .same = true := rfl
example : Guard.recompute edge .id lo (.atom .two (.eq x .zero)) rows = false := rfl
example : Guard.recompute edge .id lo (.atom .aux (.eq y .zero)) (.rows [0,1]) = false := rfl
example : Guard.recompute edge .id lo lo (.rows []) = false := rfl

private def le := Guard.atom .aux (.le x y)
example : le.inv = .atom .aux (.le (.coord 1 true) (.coord 0 true)) := rfl
example : Guard.recompute crisp .op le le.inv .same = true := rfl
example : Guard.recompute crisp .op le (.atom .aux (.le x.flip y.flip)) (.rows [0,1]) =
    false := rfl
example : Guard.recompute crisp (Mode.op.comp .op) le le .same = true := rfl

private def premise := Guard.sharp (.either (.both (eq x y) (eq y .zero))
  (.both lo (eq y .one)))
example : Guard.recompute crisp .id premise (.sharp lo) (.rows [0,1]) = true := rfl
example : Guard.recompute crisp .sharp premise lo (.rows [0,1]) = true := rfl
example : Guard.recompute crisp .sharp premise hi (.rows [0,1]) = false := rfl

private def unitSplit : Split :=
  ⟨⟨.sharp lo, .sharp lo, .unit, .snd .same⟩,
   ⟨.sharp hi, .sharp hi, .unit, .snd .same⟩, rows, .same⟩
private def recheck (s : Split) := Cases.check none empty edge .id union .unitType s

-- ill-modal-sharp-disjunction-coverage, line 6. The very same arms
-- work after entering sharp and under the stronger outer premise.
example : Cases.check none empty edge .id outer .unitType unitSplit = some .coverage := rfl
example : Cases.check none empty edge .sharp outer .unitType unitSplit = none := rfl
private def split := Guard.Cert.cases (.inl .same) (.inr .same)
private def good := {unitSplit with cover := split}
example : recheck good = none := rfl
example : recheck {good with left := {good.left with domain := .sharp hi, available := rows}} =
    some .left := rfl
example : recheck {good with right := {good.right with domain := .sharp lo, available := rows}} =
    some .right := rfl

-- ill-modal-sharp-disjunction-conversion, line 9. The local restriction
-- supplies z = a separately on the two sharp faces.
private def tel : Telescope := [(.id, .var 1), (.id, .var 0), (.id, .univ 0)]
private def ctx := (build tel).get (by rfl)
private def A := Tm.var 2
private def z := Tm.var 0
private def a := Tm.var 1
private def rule : Boundary := ⟨.id, z, a, .sharp lo, .sharp hi⟩
example : rule.check ctx edge .id A = true := rfl
example : conversion ctx edge .id outer A z a rule rows = false := rfl
example (c : Guard.Cert) : conversion ctx edge .id outer A z a rule c = false := by
  cases h : conversion ctx edge .id outer A z a rule c with
  | false => rfl
  | true =>
    have bad := (conversion_sound h).2.2.2.valid generic (by intro e; contradiction) rfl
    contradiction

-- A two-value interpretation of this restricted context separates z
-- from a at the generic edge and identifies them on both boundary faces.
private def readZ (V : List Row) := !union.holds V
example (V : List Row) (h : rule.first.holds V ∨ rule.second.holds V) : readZ V = false := by
  have e : union.holds V := Bool.or_eq_true_iff.mpr h
  simp [readZ, e]
example : readZ generic ≠ false := by decide +kernel
example : conversion ctx edge .id union A z a rule split = true := rfl
example : conversion ctx edge .id (.sharp lo) A z a rule (.inl .same) = true := rfl
example : conversion ctx edge .id (.sharp hi) A z a rule (.inr .same) = true := rfl
example : conversion ctx edge .sharp outer A z a rule rows = false := rfl
example : conversion ctx edge .id union A z z rule split = false := rfl

-- Agreement from the left face is sufficient *on the overlap*.
-- Dropping that context or changing the boundary must not pass.
private def overlap : Split :=
  ⟨{good.left with term := z}, {good.right with term := a}, split,
    .boundary (.fst (.snd (.inl .same)))⟩
example : Cases.check (some rule) ctx edge .id union A overlap = none := rfl
example : Cases.check none ctx edge .id union A overlap = some .overlap := rfl
example : Cases.check (some {rule with first := .sharp hi}) ctx edge .id union A overlap =
    some .overlap := rfl
example : Cases.check (some rule) ctx edge .id union A {overlap with agree := .same} =
    some .overlap := rfl
-- Nonempty overlap at the zero endpoint with a restricted equation.
private def common : Split :=
  ⟨{overlap.left with face := .top, domain := .top},
   {overlap.right with face := .sharp lo, domain := .sharp lo},
   .inl .same, .boundary (.snd (.inl .same))⟩
example : Cases.check (some rule) ctx edge .id .top A common = none := rfl
example : Cases.check (some {rule with first := .sharp hi}) ctx edge .id .top A common =
    some .overlap := rfl

#print axioms Point.visible_flip
#print axioms Atom.visible_inv
#print axioms Point.bit_flip
#print axioms Atom.bit_inv
#print axioms Guard.inv_inv
#print axioms Guard.inv_check
#print axioms Guard.singleton
#print axioms Guard.bit_inv
#print axioms Guard.holds_inv
#print axioms Guard.vertex
#print axioms Point.bit_replace
#print axioms Atom.bit_replace
#print axioms Guard.bit_replace
#print axioms Guard.holds_replace
#print axioms Accessible.under
#print axioms Point.replace_checked
#print axioms Atom.replace_checked
#print axioms Guard.replace_checked
#print axioms Guard.closed_bit
#print axioms Guard.vertices_sound
#print axioms Guard.uniform_sound
#print axioms Guard.replay_sound
#print axioms Guard.verify_sound
#print axioms Guard.Entails.subst
#print axioms Guard.recompute_sound
#print axioms Guard.transpose
#print axioms Cases.Boundary.sound
#print axioms Cases.conversion_sound
#print axioms Cases.check_sound
#print axioms Cases.Valid.subst
#print axioms Cases.Valid.glue

end ModalCaseTests
