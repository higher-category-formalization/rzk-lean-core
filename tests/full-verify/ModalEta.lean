import RzkCore.OrderedReplay

open RzkCore RzkCore.Modal RzkCore.FullVerify
open RzkCore.Modal.Conversion

namespace ModalEtaTests

private def x := Tm.var 0
private def y := Tm.var 1
private def z := Tm.var 2
private def T := Tm.unitType
private def test := Conversion.verify 3

-- The four examples in happy-modal-basics.rzk. The type variable
-- moves from index 1 to index 2 in the constant motive.
private def locals (a v m : Mode) : Telescope := [(v, .box m x), (a, .univ 0)]
-- Replay every pair of outer and inner modes from the two pinned
-- checkers, with a crisp type and scrutinee available at either lock.
private def modes : List Mode := [.id, .op, .sharp, .flat]
private def grid := modes.map fun e => modes.map fun m =>
  test (locals .flat .flat m) (rebox e m y x) x (.box m y) .eta
#guard grid = [[true, true, true, false], [false, false, true, false],
  [false, false, true, false], [true, true, true, false]]

private def sharp := locals .id .id .sharp
private def opposite := locals .op .id .op
private def external := locals .flat .flat .sharp
private def sharpLet := Tm.letM .id .sharp y (.box .sharp z) x (.intro .sharp x)
#guard test sharp sharpLet x (.box .sharp y) .eta
#guard test opposite (rebox .id .op y x) x (.box .op y) .eta
#guard test (locals .id .id .id) (rebox .id .id y x) x (.box .id y) .eta
#guard test external (rebox .op .sharp y x) x (.box .sharp y) .eta
#guard test sharp x sharpLet (.box .sharp y) (.symm .eta)
#guard !test sharp sharpLet x (.box .sharp y) .step
#guard !test sharp sharpLet x (.box .op y) .eta

-- Keep the annotations and the shape of the body, but capture the
-- wrong variable in the motive.
private def wrong := Tm.letM .id .sharp y (.box .sharp y) x (.intro .sharp x)
#guard !test sharp wrong x (.box .sharp y) .eta

private def boxT := Tm.box .sharp T
private def two : Telescope := [(.id, boxT), (.id, boxT)]
private def left := rebox .id .sharp T x
private def ignore := Tm.letM .id .sharp T boxT x z
#guard test two left x boxT .eta
#guard test two y y boxT .step
#guard !test two left y boxT .eta
#guard test two ignore ignore boxT .step
#guard !test two ignore x boxT .eta
#guard !test two x x boxT .eta
#guard test [] (.lam .id boxT left) (.lam .id boxT x) (.pi .id boxT boxT) (.lam .eta)

-- Check each use of the value separately. With an op outer lock,
-- the local at id is visible only on the right and the local at op
-- is visible only to the let. The flat local is visible to both.
private def throughOp := rebox .op .sharp T x
private def one (m : Mode) : Telescope := [(m, boxT)]
#guard test (one .flat) throughOp x boxT .eta
#guard test (one .id) x x boxT .step
#guard !test (one .id) throughOp x boxT .eta
#guard test (one .op) throughOp throughOp boxT .step
#guard !test (one .op) throughOp x boxT .eta

-- The neutral is accessible at both endpoints, but op.comp id
-- does not allow the content variable to be used under id.
private def idT := Tm.box .id T
private def crisp : Telescope := [(.flat, idT)]
#guard test crisp (rebox .id .id T x) x idT .eta
#guard !test crisp (rebox .op .id T x) x idT .eta

-- Both flat endpoints typecheck independently. A constructor still
-- computes by β, even though the neutral has no η trace.
private def flatT := Tm.box .flat T
private def flat : Telescope := [(.id, flatT)]
private def flatLet := rebox .id .flat T x
private def boxed := Tm.intro .flat .unit
#guard test flat x x flatT .step
#guard test flat flatLet flatLet flatT .step
#guard !test flat flatLet x flatT .eta
#guard test [] (rebox .id .flat T boxed) boxed flatT .step

-- A substituted scrutinee may be a constructor. Its argument
-- discards a universe that still counts towards the trace bound.
private def high := Tm.intro .sharp (.app .id (.lam .id (.univ 1) .unit) (.univ 0))
private def highLet := rebox .id .sharp T high
#guard test [] highLet high boxT .eta
#guard test [] highLet high boxT .step
#guard !Conversion.verify 2 [] highLet high boxT .eta

private def L (h : Nat) : UniverseLimits := ⟨0, fun _ => 0, h⟩
private def stream (h : Nat) (r : Tm) : List (Ordered.Command (L h)) :=
  [.convert two left r boxT .eta, .convert [] highLet high boxT .eta]
#guard (Ordered.run [] (stream 3 x)).toOption.isSome
#guard (match Ordered.run [] (stream 3 y) with | .error err => some err | _ => none) =
  some (.locked .comparison)
#guard (match Ordered.run [] (stream 2 x) with | .error err => some err | _ => none) =
  some (.locked .comparison)

#print axioms rebox_sub
#print axioms EqAt.typed
#print axioms EqAt.subst
#print axioms Bounded.eqAt
#print axioms Bounded.safe
#print axioms Bounded.availableType
#print axioms Conversion.check_sound
#print axioms Conversion.verify_sound
#print axioms Ordered.CheckedAt.conversions
#print axioms Ordered.run_sound

end ModalEtaTests
