import RzkCore.OrderedReplay

open RzkCore RzkCore.Modal RzkCore.FullVerify
open RzkCore.Modal.Conversion

namespace ModalApplicationTests

private def T := Tm.unitType
private def U := Tm.univ 0
private def x := Tm.var 0
private def y := Tm.var 1
private def z := Tm.var 2
private def s := Tm.var 3
private def p := Tm.var 4
private def d := Tm.var 5
private def idApp (A a : Tm) := Tm.app .id (.lam .id A x) a
private def extract (A a : Tm) := Tm.letM .id .flat A (A.ren Nat.succ) (.intro .flat a) x
private def fiber (P a : Tm) := Tm.app .id P (.intro .flat a)

-- conv-ascribe.rzk, newest first: consume, a, t, s, P, D.
private def locals (index : Tm) : Telescope :=
  [(.id, .pi .id (fiber s index) T), (.id, fiber z (idApp s y)),
   (.flat,z), (.flat,y), (.id, .pi .id (.box .flat x) U), (.flat,U)]
private def indexed : Application :=
  ⟨locals z, .id, x, .id, y, fiber p (extract d s), 0,
    .congr .flat (idApp d s) (extract d s) d (fiber d x) (.trans s .step (.symm .step)),
    .congr .flat (extract d s) s d (fiber d x) .step, T⟩
private def wrongIndex := {indexed with annotation := fiber p (extract d z)}
private def wrongConsumer := {indexed with locals := locals y}

#guard indexed.verify 2
#guard !wrongIndex.verify 2
#guard !wrongConsumer.verify 2
#guard !Application.verify {indexed with input := .step} 2
#guard !Application.verify {indexed with consumer := .step} 2
#guard !Application.verify {indexed with level := 1} 2
#guard !Application.verify {indexed with binder := .flat} 2
#guard !Application.verify {indexed with fn := y} 2
-- The consumer can agree with the *wrong* annotation. The first comparison
-- must still reject the argument at the other index.
#guard !Application.verify {wrongIndex with
  locals := locals y
  consumer := .congr .flat (extract d z) z d (fiber d x) .step} 2
-- Structural synthesis still fails on the erased application.
#guard (build indexed.locals).any fun Γ => (infer Γ indexed.term).isNone

-- consume-dependent.rzk: consume, b, a, P, E, D. The consumer is ordinary,
-- the argument and both comparisons live under its flat binder.
private def consume (m : Mode) (body result : Tm) : Application :=
  ⟨[(.id, .pi .flat p body), (.flat,s), (m,z), (.id, .pi .flat y U),
    (.flat,U), (.flat,U)], .id, x, .flat, z, extract U d, 0, .symm .step, .step, result⟩
private def dependent := consume .flat (.app .flat s x) (.app .flat s z)
private def wrongType := {dependent with annotation := extract U p}
private def wrongOutput := {dependent with result := Tm.app .flat s y}
private def accessible := consume .flat T T
private def inaccessible := consume .id T T

#guard dependent.verify 2
#guard !wrongType.verify 2
#guard !wrongOutput.verify 2
#guard accessible.verify 2
#guard !inaccessible.verify 2
#guard !Application.verify {accessible with mode := .flat} 2
#guard !Application.verify {accessible with binder := .id} 2
#guard !Application.verify {accessible with result := .unit} 2

-- The open Pi codomain is formed and the claimed result is its literal
-- instance. Substitution of a converted argument can still leave a raw
-- type error in the index of the result.
private def redex := idApp U T
private def specialize (A : Tm) (q : Trace) : Application :=
  ⟨[(.id, .pi .id redex (.app .id z x)), (.id,A), (.id,.pi .id redex U)],
    .id, x, .id, y, redex, 0, q, .step, .app .id z y⟩
#guard (specialize redex .step).verify 2
#guard !(specialize T (.symm .step)).verify 2
#guard Application.verify {(specialize T (.symm .step)) with
  locals := [(.id, .pi .id redex T), (.id,T), (.id,.pi .id redex U)], result := T} 2

-- Erased high intermediate, tested separately on each comparison.
private def high := Tm.app .id (.lam .id (.univ 1) T) U
private def detour := Trace.trans high (.symm .step) .step
private def simple : Application := ⟨[], .id, .lam .id T x, .id, .unit, T, 0, .step, .step, T⟩
private def highInput := {simple with input := detour}
private def highConsumer := {simple with consumer := detour}
#guard simple.verify 1
#guard !simple.verify 0
#guard highInput.verify 3
#guard highConsumer.verify 3
#guard !highInput.verify 2
#guard !highConsumer.verify 2

-- Discarding a high argument in the function or its input still costs height.
private def discard (t : Tm) := Tm.app .id (.lam .id (.univ 1) t) U
private def highFn := {simple with fn := discard simple.fn}
private def highArg := {simple with arg := discard simple.arg}
#guard highFn.verify 3
#guard !highFn.verify 2
#guard highArg.verify 3
#guard !highArg.verify 2

-- Only a trace intermediate uses the local. Both checks must enter the
-- actual binder lock even when the argument and the annotation are closed.
private def hidden := Trace.trans (.app .id (.lam .id T T) x) (.symm .step) .step
private def locked (m : Mode) (i c : Trace) :=
  {simple with locals := [(m,T)], fn := .lam .flat T x, binder := .flat, input := i, consumer := c}
#guard (locked .flat hidden .step).verify 2
#guard !(locked .id hidden .step).verify 2
#guard (locked .flat .step hidden).verify 2
#guard !(locked .id .step hidden).verify 2

#print axioms Applied.formed
#print axioms Applied.subst
#print axioms Application.Checked.pi
#print axioms Application.Checked.applied
#print axioms Application.Valid.sound
#print axioms Application.verify_sound

private def L (h : Nat) : UniverseLimits := ⟨0, fun _ => 0, h⟩
private def commands (h : Nat) (a : Application) : List (Ordered.Command (L h)) :=
  [.consume indexed, .consume a, .consume dependent]
private def failure (h : Nat) (a : Application) :=
  match Ordered.run [] (commands h a) with
  | .error e => some e
  | .ok _ => none
#guard failure 2 accessible = none
#guard failure 2 inaccessible = some (.locked .comparison)
#guard failure 2 wrongIndex = some (.locked .comparison)
#guard failure 2 wrongConsumer = some (.locked .comparison)
#guard failure 2 wrongOutput = some (.locked .comparison)
#guard failure 2 highConsumer = some (.locked .comparison)
#guard (Ordered.run [] (commands 3 highConsumer)).toOption.map
  (fun (_, rs) => Ordered.lookups (commands 3 highConsumer) rs) = some []

example {h a ds rs} (ok : Ordered.run [] (commands h a) = .ok (ds, rs)) :
    a.Valid h :=
  (Ordered.run_sound ok).ordered.localValid (.consume a) (by simp [commands])

#print axioms Ordered.CheckedAt.localValid
#print axioms Ordered.CheckedAt.project
#print axioms Ordered.run_sound

end ModalApplicationTests
