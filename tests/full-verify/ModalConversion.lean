import RzkCore.OrderedReplay

open RzkCore RzkCore.Modal RzkCore.FullVerify
open RzkCore.Modal.Conversion

namespace ModalConversionTests

private def T := Tm.unitType
private def x := Tm.var 0
private def y := Tm.var 1
private def z := Tm.var 2
private def beta (a : Tm) := Tm.app .id (.lam .id T x) a
private def box (a : Tm) := Tm.intro .flat a
private def flatT := Tm.box .flat T
private def extractFlat (a : Tm) := Tm.letM .id .flat T T (box a) x
private def two (a : Tm) : Trace := .trans a .step (.symm .step)
private def crisp : Telescope := [(.flat,T)]
private def ordinary : Telescope := [(.id,T)]
private def test := Conversion.verify 3

-- A common reduct does not require either endpoint to be the other
-- endpoint's immediate reduct. The hole is used under a flat lock.
private def l := extractFlat (beta x)
private def boxTrace := Trace.congr .flat l (beta x) T (box x) .step
#guard test crisp (box l) (box (beta x)) flatT boxTrace
#guard test crisp (box (beta x)) (box l) flatT (.symm boxTrace)
#guard !test ordinary (box l) (box (beta x)) flatT boxTrace
#guard !test crisp (box l) (box (beta x)) flatT .step
#guard !test crisp (box l) (box (beta x)) flatT (.congr .id l (beta x) T (box x) .step)
#guard test crisp (beta x) (extractFlat x) T (two x)
#guard !test crisp (beta x) (extractFlat x) T (two .unit)
#guard !test crisp (beta x) (extractFlat x) T (.trans x .step .step)

-- In a dependent family P : flat Unit → U, compare two indexed type
-- expressions. The result classifier agrees on both sides.
private def family : Telescope := [(.id, .pi .id flatT (.univ 0)), (.flat,T), (.flat,T)]
private def fiber (p a : Tm) := Tm.app .id p (box a)
private def fiberTrace := Trace.congr .flat (beta y) (extractFlat y) T (fiber y x) (two y)
#guard test family (fiber x (beta y)) (fiber x (extractFlat y)) (.univ 0) fiberTrace
#guard !test family (fiber x (beta y)) (fiber x (extractFlat z)) (.univ 0)
  (.congr .flat (beta y) (extractFlat z) T (fiber y x) (two y))

-- Typing each application separately does not put both in the same
-- syntactic fiber. This trace does not perform implicit transport.
private def dep : Telescope :=
  [(.id,T), (.id,.pi .id T (.app .id y x)), (.id,.pi .id T (.univ 0))]
private def atArg (a : Tm) := Tm.app .id y a
private def atType (a : Tm) := Tm.app .id z a
#guard test dep (atArg x) (atArg x) (atType x) .step
#guard test dep (atArg (beta x)) (atArg (beta x)) (atType (beta x)) .step
#guard !test dep (atArg (beta x)) (atArg x) (atType (beta x))
  (.congr .id (beta x) x T (.app .id z x) .step)
#guard test dep (atType (beta x)) (atType x) (.univ 0)
  (.congr .id (beta x) x T (.app .id (.var 3) x) .step)

private def combine (f a b : Tm) := Tm.app .id (.app .id f a) b
private def bin := Tm.pi .id T (.pi .id T T)
private def funcs : Telescope := [(.id,bin), (.flat,T)]
private def left := Tm.letM .id .flat T T (box x) (combine z x x)
private def right := combine y (beta x) x
private def bodyTrace := Trace.trans (combine y x x) .step
  (.symm (.congr .id (beta x) x T (combine z x y) .step))
private def fn (a : Tm) := Tm.lam .flat T a
private def fnTy := Tm.pi .flat T T
#guard test funcs (fn left) (fn right) fnTy (.lam bodyTrace)
#guard !test funcs (fn left) (fn (combine y (beta x) z)) fnTy (.lam bodyTrace)
#guard !test funcs (fn left) (.lam .id T right) fnTy (.lam bodyTrace)
#guard !test funcs (fn left) (fn right) (.pi .id T T) (.lam bodyTrace)

-- A neutral box neither opens nor changes. Only its branch computes.
private def neutral : Telescope := [(.id, flatT), (.id, flatT), (.id, bin)]
private def stuck (v b : Tm) := Tm.letM .id .flat T T v b
private def binary (a b : Tm) := combine (.var 3) a b
private def branchTrace := Trace.trans (binary x x)
  (.congr .id (beta x) x T (combine (.var 4) y x) .step)
  (.symm (.congr .id (extractFlat x) x T (combine (.var 4) x y) .step))
#guard test neutral (stuck x (binary x (beta x))) (stuck x (binary (extractFlat x) x))
  T (.letM branchTrace)
#guard !test neutral (stuck x (binary x (beta x))) (stuck y (binary (extractFlat x) x))
  T (.letM branchTrace)

-- The body can duplicate the hole underneath another binder. The
-- innermost variable stays bound while the inserted term is weakened.
private def pair (a b : Tm) := Tm.pair .id T T a b
private def twice (a : Tm) := Tm.lam .id T (pair a a)
private def copied := Trace.congr .id (beta x) x T (twice y) .step
private def twiceType := Tm.pi .id T (.sigma .id T T)
#guard test ordinary (twice (beta y)) (twice y) twiceType copied
#guard !test ordinary (twice (beta y)) (twice x) twiceType copied

-- The codomain expression is convertible, the written binder mode
-- must still match. Its hole is outside the bound variable.
private def fromBox := Tm.letM .id .flat (.univ 0) (.univ 0) (box T) x
private def fromApp := Tm.app .id (.lam .id (.univ 0) x) T
private def productTrace := Trace.congr .id fromBox fromApp (.univ 0)
  (.pi .flat T y) (two T)
#guard test [] (.pi .flat T fromBox) (.pi .flat T fromApp) (.univ 0) productTrace
#guard !test [] (.pi .flat T fromBox) (.pi .id T fromApp) (.univ 0) productTrace

-- Both endpoints fit at height two. The trace itself does not.
private def high := Tm.app .id (.lam .id (.univ 1) .unit) (.univ 0)
private def throughHigh := Trace.trans high (.symm .step) .step
#guard Conversion.verify 2 [] .unit .unit T .step
#guard !Conversion.verify 2 [] .unit .unit T throughHigh
#guard test [] .unit .unit T throughHigh
private def ignored := Trace.congr .id (.univ 0) (.univ 0) (.univ 1) .unit .step
#guard !Conversion.verify 2 [] .unit .unit T ignored
#guard test [] .unit .unit T ignored
#guard !test ordinary .unit .unit T (.congr .flat x x T .unit .step)
#guard test crisp .unit .unit T (.congr .flat x x T .unit .step)

private def L (h : Nat) : UniverseLimits := ⟨0, fun _ => 0, h⟩
private def stream (h : Nat) : List (Ordered.Command (L h)) :=
  [.compare crisp (beta x) x T, .convert [] .unit .unit T throughHigh,
    .convert funcs (fn left) (fn right) fnTy (.lam bodyTrace)]
#guard (Ordered.run [] (stream 3)).toOption.map (fun (_, rs) => Ordered.lookups (stream 3) rs) =
  some []
#guard (match Ordered.run [] (stream 2) with | .error err => some err | _ => none) =
  some (.locked .comparison)

#print axioms EqAt.typed
#print axioms EqAt.subst
#print axioms Bounded.eqAt
#print axioms Bounded.safe
#print axioms Bounded.availableType
#print axioms Conversion.check_sound
#print axioms Conversion.verify_sound
#print axioms Ordered.CheckedAt.conversions
#print axioms Ordered.CheckedAt.project
#print axioms Ordered.run_sound

end ModalConversionTests
