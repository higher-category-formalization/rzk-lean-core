import RzkCore.ModalConversion

open RzkCore.Modal RzkCore.Modal.Conversion RzkCore.FullVerify.Locked

namespace ModalPiEtaTests

private def v := Tm.var
private def U := Tm.univ 0
private def test := Conversion.verify 2

private def underFlat (tel : Telescope) (t r A : Tm) (tr : Trace) :=
  checkTelescope 2 tel && (build tel).any fun Γ =>
    Conversion.check 2 (Layer.lock Γ .flat) t r A tr

-- D : U, B : Π (x : D) → U, f : Π (x : D) → B x.
-- Both B and f take their argument under m. Only x is new under the lock.
private def dep (m : Mode) (i : Nat) := Tm.pi m (v i) (.app m (v i) (v 0))
private def locals (m n : Mode) : Telescope :=
  [(n, dep m 1), (.flat, .pi m (v 0) U), (.flat, U)]
private def expanded (m : Mode) := Tm.lam m (v 2) (.app m (v 1) (v 0))
private def modes := [Mode.id, .flat, .op, .sharp]
#guard modes.all fun m => underFlat (locals m .flat) (expanded m) (v 0) (dep m 2) .piEta
#guard modes.all fun m => underFlat (locals m .flat) (v 0) (expanded m) (dep m 2) (.symm .piEta)
#guard modes.all fun m => test (locals m .id) (expanded m) (v 0) (dep m 2) .piEta
#guard modes.all fun m => !underFlat (locals m .id) (expanded m) (v 0) (dep m 2) .piEta

private def crisp := locals .op .flat
private def F := dep .op 2
private def t := expanded .op
#guard !test crisp t (v 0) F .step
#guard !compareAt 2 crisp t (v 0) F
#guard !test crisp (expanded .id) (v 0) F .piEta
#guard !test crisp (.lam .op (v 2) (.app .id (v 1) (v 0))) (v 0) F .piEta
#guard !test crisp t (v 0) (dep .id 2) .piEta
#guard test crisp (.pi .op (v 2) (v 3)) (.pi .op (v 2) (v 3)) U .step
#guard !test crisp t (v 0) (.pi .op (v 2) (v 3)) .piEta
#guard !test crisp (v 0) (v 0) F .piEta
#guard !test [] .unit .unit .unitType .piEta

-- For g : D → D → D and a : D, compare λ x → g a x
-- to the neutral g a. Capturing a and ignoring x both preserve typing.
private def arrow (i : Nat) := Tm.pi .id (v i) (v (i+1))
private def ctx : Telescope :=
  [(.flat, v 1), (.flat, .pi .id (v 0) (arrow 1)), (.flat, U)]
private def ga := Tm.app .id (v 1) (v 0)
private def body (i j : Nat) := Tm.lam .id (v 2) (.app .id (.app .id (v 2) (v i)) (v j))
#guard underFlat ctx (body 1 0) ga (arrow 2) .piEta
#guard underFlat ctx (body 0 0) (body 0 0) (arrow 2) .step
#guard underFlat ctx (body 1 1) (body 1 1) (arrow 2) .step
#guard !underFlat ctx (body 0 0) ga (arrow 2) .piEta
#guard !underFlat ctx (body 1 1) ga (arrow 2) .piEta

-- Instantiating f by a lambda preserves its own bound variable.
-- A discarded argument inside the function still costs height three.
private def T := Tm.pi .id .unitType .unitType
private def idFn := Tm.lam .id .unitType (v 0)
private def high := Tm.app .id (.lam .id (.univ 1) idFn) U
private def after (f : Tm) := (expandPi .id .unitType (v 0)).sub (Tm.single f)
#guard test [] (after idFn) idFn T .piEta
#guard Conversion.verify 3 [] (after high) high T .piEta
#guard !test [] (after high) high T .piEta
#guard Conversion.verify 3 [] high (after high) T (.symm .piEta)
#guard !test [] high (after high) T (.symm .piEta)

#print axioms expandPi_sub
#print axioms expandPi_typed
#print axioms EqAt.typed
#print axioms EqAt.subst
#print axioms Bounded.eqAt
#print axioms Bounded.safe
#print axioms Bounded.availableType
#print axioms Conversion.check_sound
#print axioms Conversion.verify_sound

end ModalPiEtaTests
