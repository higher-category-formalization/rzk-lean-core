import RzkCore.OrderedReplay

open RzkCore.Modal RzkCore.Modal.Conversion RzkCore.FullVerify.Locked

namespace ModalPairEtaTests

private def v := Tm.var
private def U := Tm.univ 0
private def p := v 0
private def q := v 1
private def test := Conversion.verify 2

private def underFlat (tel : Telescope) (t r A : Tm) (tr : Trace) :=
  checkTelescope 2 tel && (build tel).any fun Γ =>
    Conversion.check 2 (Layer.lock Γ .flat) t r A tr

-- D E : U, q p : Σ (_ : D), E. The code for E is under one more binder.
private def product (i : Nat) := Tm.sigma .id (v i) (v i)
private def locals (m : Mode) : Telescope :=
  [(m, product 2), (.flat, product 1), (.flat, U), (.flat, U)]
private def crisp := locals .flat
private def hidden := locals .id
private def S := product 3
private def pair (a b : Tm) := Tm.pair .id (v 3) (v 3) (.fst a) (.snd b)

#guard underFlat crisp (pair p p) p S .sigmaEta
#guard underFlat crisp q (pair q q) S (.symm .sigmaEta)
#guard underFlat crisp (pair p q) (pair p q) S .step
#guard underFlat crisp (pair q p) (pair q p) S .step
#guard !underFlat crisp (pair p q) p S .sigmaEta
#guard !underFlat crisp (pair q p) p S .sigmaEta
#guard !underFlat crisp (pair p p) q S .sigmaEta
#guard test hidden (pair p p) p S .sigmaEta
#guard !underFlat hidden (pair p p) p S .sigmaEta
#guard !test crisp (pair p p) p S .step
#guard !compareAt 2 crisp (pair p p) p S

-- Replay the same locked comparison inside a flat introduction.
private def boxed (t : Tm) :=
  test crisp (.intro .flat t) (.intro .flat p) (.box .flat S)
    (.congr .flat t p S (.intro .flat (v 0)) .sigmaEta)
#guard boxed (pair p p)
#guard !boxed (pair p q)

-- D : U, B : D → U, p : Σ (x : D), B x. The second projection
-- synthesizes B (fst p), with the free family shifted under x.
private def fiber (i : Nat) (x : Tm) := Tm.app .id (v i) x
private def dep : Telescope :=
  [(.flat, .sigma .id (v 1) (fiber 1 (v 0))), (.flat, .pi .id (v 0) U), (.flat, U)]
private def B := fiber 2 (v 0)
private def depTy := Tm.sigma .id (v 2) B
private def repack := Tm.pair .id (v 2) B (.fst p) (.snd p)
#guard underFlat dep (.snd p) (.snd p) (fiber 1 (.fst p)) .step
#guard underFlat dep repack p depTy .sigmaEta
#guard !underFlat dep repack p (.sigma .id (v 2) (fiber 2 (.fst (v 1)))) .sigmaEta

-- All four pair types admit a visible neutral. Only identity-mode
-- projections are supported, even for a constant family.
private def neutral (m : Mode) (expand : Bool) :=
  let A := Tm.sigma m .unitType .unitType
  let t := Tm.pair m .unitType .unitType (.fst p) (.snd p)
  underFlat [(.flat, A)] (if expand then t else p) p A (if expand then .sigmaEta else .step)
#guard [Mode.id, .flat, .op, .sharp].all (fun m => neutral m false)
#guard [Mode.id, .flat, .op, .sharp].map (fun m => neutral m true) = [true, false, false, false]

private def singleUnit (m : Mode) : Telescope := [(m, .unitType)]
#guard underFlat (singleUnit .flat) p .unit .unitType .unitEta
#guard underFlat (singleUnit .flat) .unit p .unitType (.symm .unitEta)
#guard test (singleUnit .id) p .unit .unitType .unitEta
#guard !underFlat (singleUnit .id) p .unit .unitType .unitEta
#guard !test (singleUnit .flat) p .unit .unitType .step
#guard !compareAt 2 (singleUnit .flat) p .unit .unitType
#guard !test (singleUnit .flat) p p .unitType .unitEta
#guard !test crisp p .unit .unitType .unitEta
#guard !test crisp p p S .unitEta

-- Substitution can replace either neutral by a term discarding U₁.
-- Check the resulting trace again, even when its type fits at height one.
private def high := Tm.app .id (.lam .id (.univ 1) .unit) U
private def closed := Tm.pair .id .unitType .unitType high .unit
private def expanded := Tm.pair .id .unitType .unitType (.fst p) (.snd p)
private def after := expanded.sub (Tm.single closed)
private def T := Tm.sigma .id .unitType .unitType
#guard Conversion.verify 3 [] high .unit .unitType .unitEta
#guard !test [] high .unit .unitType .unitEta
#guard Conversion.verify 3 [] after closed T .sigmaEta
#guard !test [] after closed T .sigmaEta

#print axioms EqAt.typed
#print axioms EqAt.subst
#print axioms Bounded.eqAt
#print axioms Bounded.safe
#print axioms Bounded.availableType
#print axioms Conversion.check_sound
#print axioms Conversion.verify_sound

open RzkCore RzkCore.FullVerify
private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def program (t : Tm) : List (Ordered.Command L) :=
  [.convert (singleUnit .flat) p .unit .unitType .unitEta,
   .convert crisp (.intro .flat t) (.intro .flat p) (.box .flat S)
     (.congr .flat t p S (.intro .flat (v 0)) .sigmaEta),
   .convert dep repack p depTy .sigmaEta]
#guard (Ordered.run [] (program (pair p p))).toOption.map
  (fun (_, rs) => Ordered.lookups (program (pair p p)) rs) = some []
#guard (match Ordered.run [] (program (pair p q)) with
  | .ok _ => none | .error e => some e) = some (.locked .comparison)
#print axioms Ordered.run_sound

end ModalPairEtaTests
