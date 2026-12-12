import RzkCore.OrderedReplay

open RzkCore.Modal RzkCore.FullVerify.Locked

namespace ModalProjectionTests

private def q := Tm.var
private def eqU := Tm.identity .unitType
private def atOne (tel : Telescope) (t A : Tm) := compareAt 1 tel t t A

-- Γ = c : Unit, p : Σ (x : Unit), c = x. Substitution must retain c
-- and insert fst p at x, even when p is neutral.
private def anchor : Telescope := [(.flat, .unitType)]
private def family := eqU (q 1) (q 0)
private def inputs (m : Mode) : Telescope := (m, .sigma .id .unitType family) :: anchor
private def first := Tm.fst (q 0)
private def second := Tm.snd (q 0)
private def result := eqU (q 1) first

example : atOne (inputs .id) first .unitType = true := rfl
example : atOne (inputs .id) second result = true := rfl
example : atOne (inputs .id) second (eqU first (q 1)) = false := rfl
example : atOne (inputs .id) second (eqU (q 1) (q 1)) = false := rfl
example : step first = none := rfl
example : step second = none := rfl
example : infer empty (.fst .unit) = none := rfl
example : infer empty (.snd .unit) = none := rfl

-- The mode of p in the telescope controls access under the inner lock.
-- The Σ binder remains ordinary in both contexts.
example : atOne (inputs .flat) (.intro .flat first) (.box .flat .unitType) = true := rfl
example : atOne (inputs .id) (.intro .flat first) (.box .flat .unitType) = false := rfl
example : atOne (inputs .flat) (.intro .flat second) (.box .flat result) = true := rfl
example : atOne (inputs .id) (.intro .flat second) (.box .flat result) = false := rfl
example : atOne ((.id, .unitType) :: inputs .flat) (second.ren Nat.succ)
    (eqU (q 2) (.fst (q 1))) = true := rfl

-- Substituting (c, refl c) for p leaves c = fst (c, refl c) as the
-- exact result. The second field has type c = c before conversion.
private def proofC := Tm.refl .unitType (q 0)
private def pairC := Tm.pair .id .unitType family (q 0) proofC
private def projected := eqU (q 0) (.fst pairC)
private def stored := eqU (q 0) (q 0)

example : result.sub (Tm.single pairC) = projected := rfl
example : compareAt 1 anchor (.fst pairC) (q 0) .unitType = true := rfl
example : compareAt 1 anchor (.fst pairC) .unit .unitType = false := rfl
example : atOne anchor (.snd pairC) projected = true := rfl
example : atOne anchor proofC stored = true := rfl
example : atOne anchor (.snd pairC) stored = false := rfl
example : step (.snd pairC) = none := rfl
example : compareAt 1 anchor (.snd pairC) proofC projected = false := rfl

-- Constant in x but open in c. Here raw second projection β applies.
private def constant := Tm.pair .id .unitType (eqU (q 1) (q 1)) .unit proofC
example : compareAt 1 anchor (.snd constant) proofC stored = true := rfl
example : compareAt 1 anchor (.snd constant) (.refl .unitType .unit) stored = false := rfl
example : step (.snd constant) = some proofC := rfl
example : step ((Tm.snd constant).sub (Tm.single .unit)) = some (.refl .unitType .unit) := rfl

-- Each nonidentity pair passes formation and introduction. Both
-- projections remain outside this fragment, even for closed products.
private def product (m : Mode) := Tm.pair m .unitType .unitType .unit .unit
private def acceptsPair (m : Mode) := atOne [] (product m) (.sigma m .unitType .unitType)
private def projects (m : Mode) := [Tm.fst (product m), .snd (product m)].map fun t =>
  (infer empty t, step t)
example (m : Mode) : acceptsPair m = true := by cases m <;> rfl
example : projects .id = [(some .unitType, some .unit), (some .unitType, some .unit)] := rfl
example : projects .flat = [(none, none), (none, none)] := rfl
example : projects .op = [(none, none), (none, none)] := rfl
example : projects .sharp = [(none, none), (none, none)] := rfl

-- An op-locked field cannot be read in the surrounding context.
private def trapped : Telescope := [(.op, .unitType)]
private def opPair := Tm.pair .op .unitType .unitType (q 0) .unit
example : atOne trapped opPair (.sigma .op .unitType .unitType) = true := rfl
example : atOne trapped (q 0) .unitType = false := rfl
example : atOne trapped (.fst opPair) .unitType = false := rfl
example : compareAt 1 trapped (.fst opPair) (q 0) .unitType = false := rfl

-- The discarded field still needs a universe successor below the bound.
private def hidden := Tm.app .id (.lam .id (.univ 1) .unit) (.univ 0)
private def left := Tm.fst (.pair .id .unitType .unitType .unit hidden)
private def right := Tm.snd (.pair .id .unitType .unitType hidden .unit)
example : compareAt 3 [] left .unit .unitType = true := rfl
example : compareAt 2 [] left .unit .unitType = false := rfl
example : compareAt 3 [] right .unit .unitType = true := rfl
example : compareAt 2 [] right .unit .unitType = false := rfl

-- A projection can itself appear as a type. Both forms retain the
-- universe annotation inside the pair when checking syntactic bounds.
private def types := Tm.pair .id (.univ 1) (.univ 1) (.univ 0) (.univ 0)
example : compareAt 3 [] (.fst types) (.univ 0) (.univ 1) = true := rfl
example : compareAt 3 [] (.snd types) (.univ 0) (.univ 1) = true := rfl
example : fits 2 (.fst types) = true := rfl
example : fits 2 (.snd types) = true := rfl
example : fits 1 (.fst types) = false := rfl
example : fits 1 (.snd types) = false := rfl

open RzkCore RzkCore.FullVerify RzkCore.Modal.Conversion
-- The same first projection step transports either second component
-- to the other fiber. Raw second projection still cannot perform it.
private def change : Trace := .congr .id (.fst pairC) (q 0) .unitType family .step
private def reduce : Ascription := ⟨anchor, .id, .snd pairC, stored, 0, change⟩
private def expand : Ascription := ⟨anchor, .id, proofC, projected, 0, .symm change⟩
#guard reduce.verify 1
#guard expand.verify 1
#guard !Ascription.verify {reduce with trace := .step} 1
#guard !Ascription.verify {reduce with target := eqU (q 0) .unit} 1
#guard !Ascription.verify {expand with trace := change} 1

private def L : UniverseLimits := ⟨0, fun _ => 0, 1⟩
private def stream (r : Ascription) : List (Ordered.Command L) :=
  [.compare anchor (.fst pairC) (q 0) .unitType, .ascribe r, .ascribe expand]
#guard (Ordered.run [] (stream reduce)).toOption.map
  (fun (_, rs) => Ordered.lookups (stream reduce) rs) = some []
#guard (match Ordered.run [] (stream {reduce with trace := .step}) with
        | .error e => some e | _ => none) = some (.locked .comparison)
#print axioms Ascribed.sndPair
#print axioms Ascription.verify_sound
#print axioms Ordered.run_sound

#print axioms Has.subst
#print axioms infer_sound
#print axioms Step.preserve
#print axioms Step.subst
#print axioms compare_sound

end ModalProjectionTests
