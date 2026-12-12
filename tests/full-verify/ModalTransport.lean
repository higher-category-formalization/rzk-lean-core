import RzkCore.OrderedReplay

open RzkCore.Modal RzkCore.Modal.Conversion

namespace ModalTransportTests

-- D : U, P : D → U, x : D, c b : P x, all accessible under flat.
private def q := Tm.var
private def app := Tm.app .id
private def inputs (m : Mode) : Telescope :=
  [(m, app (q 2) (q 1)), (.flat, app (q 1) (q 0)), (.flat, q 1),
   (.flat, .pi .id (q 0) (.univ 0)), (.flat, .univ 0)]
private def D := q 4
private def P := q 3
private def x := q 2
private def c := q 1
private def b := q 0
private def F := app (q 4) (q 0)
private def A := app P x
private def pair (u : Tm) := Tm.pair .id D F x u
private def projected (u : Tm) := app P (.fst (pair u))
private def fibers (u : Tm) := Trace.congr .id (.fst (pair u)) x D F .step
private def beta (u : Tm) : TransportTrace := .sndPair (fibers u)
private def projection : Transport :=
  ⟨inputs .flat, .flat, .snd (pair b), b, A, 0, beta b⟩

#guard projection.verify 2
#guard step projection.left = none
#guard !Transport.verify {projection with trace := .exact .step} 2
#guard !Transport.verify {projection with trace := .sndPair .step} 2
#guard !Transport.verify {projection with trace := .sndPair (.symm (fibers b))} 2
#guard !Transport.verify {projection with trace := beta c} 2
#guard !Transport.verify {projection with target := projected b} 2
#guard !Transport.verify {projection with level := 1} 2
#guard !Transport.verify {projection with locals := inputs .id} 2
#guard Transport.verify {projection with locals := inputs .id, mode := .id} 2

-- Both b and c have the common type. Neither one can stand in for
-- the other as the computed second field.
#guard Transport.verify {projection with left := .snd (pair c), right := c, trace := beta c} 2
#guard !Transport.verify {projection with right := c} 2
#guard !Transport.verify {projection with left := .snd (pair c), trace := beta c} 2
#guard !Transport.verify {projection with left := c, trace := .convert A (.exact .step) .step} 2

private def reverse := {projection with left := b, right := projection.left}
#guard !reverse.verify 2
#guard Transport.verify {reverse with trace := .symm (beta b)} 2
private def atProjection :=
  {projection with
    target := projected b
    trace := .convert A (beta b) (.symm (fibers b))}
#guard atProjection.verify 2
#guard !Transport.verify {atProjection with target := projected c} 2
#guard !Transport.verify {atProjection with trace := .convert A (beta b) (fibers b)} 2

-- The projected field is itself a redex. β at the common type
-- follows a dependent β whose left endpoint synthesizes another type.
private def redex := app (.lam .id A (q 0)) b
private def chain :=
  {projection with
    left := .snd (pair redex)
    trace := .trans redex (beta redex) (.exact .step)}
#guard chain.verify 2
#guard !Transport.verify {chain with trace := beta redex} 2
#guard !Transport.verify {chain with trace := .trans b (beta redex) (.exact .step)} 2
#guard !Transport.verify {chain with right := c} 2

-- An erased argument can hide excess height in the term comparison or
-- in the fiber conversion. All displayed endpoints fit at height two.
private def high (u : Tm) := app (.lam .id (.univ 1) (u.ren Nat.succ)) (.univ 0)
private def detour (u : Tm) := Trace.trans (high u) (.symm .step) .step
private def hiddenTerm :=
  {projection with
    trace :=
      .trans (high b) (.trans b (beta b) (.exact (.symm .step))) (.exact .step)}
private def hiddenFiber :=
  {projection with trace := .sndPair (.trans A (fibers b) (detour A))}
private def hiddenChange :=
  {projection with trace := .convert A (beta b) (detour A)}
#guard hiddenTerm.verify 3
#guard !hiddenTerm.verify 2
#guard hiddenFiber.verify 3
#guard !hiddenFiber.verify 2
#guard hiddenChange.verify 3
#guard !hiddenChange.verify 2

-- The exact case must audit the classifier, including a bare universe.
private def bare : Transport :=
  ⟨[], .id, .unitType, .unitType, .univ 0, 1, .exact .step⟩
#guard bare.verify 2
#guard !bare.verify 1
#guard !Transport.verify {bare with level := 0} 2

-- The pair's own binder must be ordinary, even for a closed product.
private def closed (m : Mode) : Transport :=
  ⟨[], .id, .snd (.pair m .unitType .unitType .unit .unit), .unit, .unitType, 0, .sndPair .step⟩
#guard (closed .id).verify 1
#guard !(closed .flat).verify 1
#guard !(closed .sharp).verify 1
#guard !(closed .op).verify 1
-- The field and both fibers still check, but the first component does not.
#guard !Transport.verify {closed .id with
  left := .snd (.pair .id .unitType .unitType .unitType .unit)} 2
#guard (closed .id).verify 2

-- A neutral second projection has no stored field.
private def neutral : Transport :=
  ⟨[(.id, .sigma .id .unitType .unitType)], .id, .snd b, .snd b, .unitType, 0, .exact .step⟩
#guard neutral.verify 1
#guard !Transport.verify {neutral with trace := .sndPair .step} 1

-- Instantiate a free variable occurring in both fields and in both
-- positions of the result. Substitution also traverses the fiber binder.
private def diag (u : Tm) := Tm.identity .unitType u u
private def path (u : Tm) := Tm.refl .unitType u
private def second (u : Tm) := Tm.snd (.pair .id .unitType (diag (q 0)) u (path u))

example : AscribedEq empty (second .unit) (path .unit) (diag .unit) 0 := by
  have ok : TransportAt 1 (extend empty .id .unitType)
      (second b) (path b) (diag b) 0
      (.sndPair (.congr .id (.fst (.pair .id .unitType (diag b) b (path b)))
        b .unitType (diag b) .step)) := checkTransport_sound (by decide)
  have sub : Admissible (extend empty .id .unitType) empty (Tm.single .unit) := .one .unit
  exact ok.eq.subst sub

#print axioms AscribedEq.typed
#print axioms AscribedEq.refl
#print axioms AscribedEq.sndBeta
#print axioms AscribedEq.subst
#print axioms TransportAt.eq
#print axioms TypedAt.convert
#print axioms TransportAt.typed
#print axioms checkTransport_sound
#print axioms Transport.verify_sound
#print axioms Transport.Valid.sound

open RzkCore RzkCore.FullVerify
private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def program (a : Transport) : List (Ordered.Command L) :=
  [.transport projection, .transport a, .transport atProjection]
private def failure (a : Transport) :=
  match Ordered.run [] (program a) with
  | .ok _ => none
  | .error e => some e
#guard (Ordered.run [] (program chain)).toOption.map
  (fun (_, rs) => Ordered.lookups (program chain) rs) = some []
#guard failure {projection with right := c} = some (.locked .comparison)
#guard failure hiddenChange = some (.locked .comparison)
#guard failure hiddenFiber = some (.locked .comparison)
#guard failure hiddenTerm = some (.locked .comparison)

example {cs : List (Ordered.Command L)} {ds rs} {a : Transport}
    (ok : Ordered.run [] cs = .ok (ds, rs)) (mem : Ordered.Command.transport a ∈ cs) :
    a.Valid L.height :=
  Ordered.CheckedAt.transports (Ordered.run_sound ok).ordered mem

#print axioms Ordered.CheckedAt.transports
#print axioms Ordered.run_sound

end ModalTransportTests
