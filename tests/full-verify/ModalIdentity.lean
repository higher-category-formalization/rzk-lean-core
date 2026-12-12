import RzkCore.OrderedReplay

open RzkCore.Modal RzkCore.FullVerify.Locked

namespace ModalIdentityTests

private def q := Tm.var
private def eqU := Tm.identity .unitType
private def reflU := Tm.refl .unitType
private def atOne (tel : Telescope) (t A : Tm) := compareAt 1 tel t t A

-- The formation and reflexivity checks keep carrier and both endpoints.
example : atOne [] (eqU .unit .unit) (.univ 0) = true := rfl
example : atOne [] (eqU .unitType .unit) (.univ 0) = false := rfl
example : atOne [] (eqU .unit .unitType) (.univ 0) = false := rfl
example : atOne [] (reflU .unit) (eqU .unit .unit) = true := rfl
example : atOne [] (reflU .unitType) (eqU .unitType .unitType) = false := rfl
private def large := Tm.identity (.univ 0) .unitType .unitType
example : compareAt 2 [] large large (.univ 1) = true := rfl
example : compareAt 2 [] large large (.univ 0) = false := rfl
example : atOne [] large (.univ 1) = false := rfl

-- Γ = a : Unit, x : Unit, p : a = x. The endpoints are flat.
-- For C(z,q) = (q =_{a=z} q), all of a, z and q must be in scope.
private def endpoints : Telescope := [(.flat, .unitType), (.flat, .unitType)]
private def inputs (m : Mode) : Telescope := (m, eqU (q 1) (q 0)) :: endpoints
private def reversed : Telescope := (.id, eqU (q 0) (q 1)) :: endpoints
private def motive := Tm.identity (eqU (q 4) (q 1)) (q 0) (q 0)
private def base := Tm.refl (eqU (q 2) (q 2)) (reflU (q 2))
private def family (x p : Tm) := Tm.identity (eqU (q 2) x) p p
private def elim (x p : Tm) := Tm.idJ .unitType (q 2) motive base x p
private def neutral := elim (q 1) (q 0)
private def result := family (q 1) (q 0)
private def redex := elim (q 2) (reflU (q 2))
private def start := family (q 2) (reflU (q 2))

example : atOne (inputs .id) neutral result = true := rfl
example : atOne reversed (q 0) (eqU (q 1) (q 2)) = true := rfl
example : atOne reversed neutral result = false := rfl
example : atOne (inputs .id) neutral start = false := rfl
example : atOne (inputs .id) (reflU (q 2)) (eqU (q 2) (q 1)) = false := rfl
example : compareAt 1 (inputs .id) (q 2) (q 1) .unitType = false := rfl
example : step neutral = none := rfl

-- A branch at the demanded result fails the base check. Swapping z
-- and q in the motive destroys formation under the two ordinary binders.
private def wrongBase := Tm.refl (eqU (q 2) (q 1)) (q 0)
private def swapped := Tm.identity (eqU (q 4) (q 0)) (q 1) (q 1)
example : atOne (inputs .id) wrongBase result = true := rfl
example : atOne (inputs .id) (.idJ .unitType (q 2) motive wrongBase (q 1) (q 0)) result =
    false := rfl
example : atOne (inputs .id) (.idJ .unitType (q 2) swapped base (q 1) (q 0)) result =
    false := rfl

-- A flat lock sees only the flat path. Fresh motive binders are ordinary,
-- even under this lock. Weakening shifts the captured anchor twice under C.
private def locked := Tm.intro .flat neutral
example : atOne (inputs .flat) locked (.box .flat result) = true := rfl
example : atOne (inputs .id) locked (.box .flat result) = false := rfl
example : atOne ((.id, .unitType) :: inputs .flat) (locked.ren Nat.succ)
    (.box .flat (result.ren Nat.succ)) = true := rfl
example : atOne (inputs .flat) (locked.ren Nat.succ) (.box .flat result) = false := rfl

-- Both abstract variables become inaccessible under an additional flat lock.
-- The instantiated base and result are well typed even in the rejected cases.
private def underBox (m : Mode) (B d : Tm) :=
  Tm.idJ .unitType .unit (.box m B) (.intro m d) .unit (reflU .unit)
private def endpointBox (m : Mode) :=
  underBox m (eqU .unit (q 1)) (reflU .unit)
private def pathBox (m : Mode) :=
  underBox m (.identity (eqU .unit (q 1)) (q 0) (q 0))
    (.refl (eqU .unit .unit) (reflU .unit))
example : infer empty (endpointBox .id) = some (.box .id (eqU .unit .unit)) := rfl
example : infer empty (endpointBox .flat) = none := rfl
example : infer empty (pathBox .id) =
    some (.box .id (.identity (eqU .unit .unit) (reflU .unit) (reflU .unit))) := rfl
example : infer empty (pathBox .flat) = none := rfl

-- Head β checks all repeated annotations, even before typing.
example : compareAt 1 (inputs .id) redex base start = true := rfl
example : step redex = some base := rfl
example : step (elim (q 1) (reflU (q 2))) = none := rfl
example : step (elim (q 2) (reflU (q 1))) = none := rfl
example : step (elim (q 2) (.refl (.univ 0) (q 2))) = none := rfl

-- A syntactic redex with an invalid base still fails typed comparison.
example : compareAt 1 [] (.idJ .unitType .unit .unitType .unit .unit (reflU .unit))
    .unit .unitType = true := rfl
example : compareAt 1 [] (.idJ .unitType .unit .unitType .unitType .unit (reflU .unit))
    .unitType .unitType = false := rfl

-- The path is discarded by this constant motive. Its internal annotation
-- still needs a successor below the bound, even though Unit fits at height 1.
private def hidden := Tm.app .id (.lam .id (.univ 1) (reflU .unit)) (.univ 0)
private def discarded := Tm.idJ .unitType .unit .unitType .unit .unit hidden
example : infer empty discarded = some .unitType := rfl
example : compareAt 3 [] discarded discarded .unitType = true := rfl
example : compareAt 2 [] discarded discarded .unitType = false := rfl

namespace Abstract

open RzkCore RzkCore.FullVerify

-- identity-j.rzk with an abstract crisp carrier D. Newest first: p, b, a, D.
private def tel (m : Mode) : Telescope :=
  [(m, .identity (q 2) (q 1) (q 0)), (.flat, q 1), (.flat, q 0), (.flat, .univ 0)]
private def pathType := Tm.identity (q 3) (q 2)
private def selfEq (z p : Tm) := Tm.identity (pathType z) p p
private def C := Tm.identity (.identity (q 5) (q 4) (q 1)) (q 0) (q 0)
private def d := Tm.refl (pathType (q 2)) (.refl (q 3) (q 2))
private def test := Tm.idJ (q 3) (q 2) C d (q 1) (q 0)
private def computed := Tm.idJ (q 3) (q 2) C d (q 2) (.refl (q 3) (q 2))
private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def stream (m : Mode) (t : Tm) : List (Ordered.Command L) :=
  [.compare (tel m) computed d (selfEq (q 2) (.refl (q 3) (q 2))),
   .convert (tel m) (.intro .flat t) (.intro .flat t)
     (.box .flat (selfEq (q 1) (q 0))) .step]

#guard (Ordered.run [] (stream .flat test)).toOption.map
  (fun (_, rs) => Ordered.lookups (stream .flat test) rs) = some []
#guard (match Ordered.run [] (stream .id test) with | .error e => some e | _ => none) =
  some (.locked .comparison)
#guard (match Ordered.run [] (stream .flat computed) with | .error e => some e | _ => none) =
  some (.locked .comparison)

-- A constant motive keeps the path out of the expected type. Only the
-- body uses p, so the lock failure is specific to the path argument.
private def constant := Tm.idJ (q 3) (q 2) (q 5) (q 2) (q 1) (q 0)
private def bodyCheck (m : Mode) :=
  compareAt 2 (tel m) (.intro .flat constant) (.intro .flat constant) (.box .flat (q 3))
#guard bodyCheck .flat
#guard !bodyCheck .id

#print axioms Admissible.instPath
#print axioms Step.subst
#print axioms Ordered.CheckedAt.project
#print axioms Ordered.run_sound

end Abstract

#print axioms Has.idMotiveInstance
#print axioms Has.subst
#print axioms infer_sound
#print axioms Step.preserve
#print axioms compare_sound

end ModalIdentityTests
