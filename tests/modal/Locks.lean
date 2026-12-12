import RzkCore.ModalContext

open RzkCore.Modal

namespace LockTests

private def ok (Γ : Telescope) (t A : Tm) := verify Γ t t A
private def q (i : Nat) := Tm.var i
private def small := Tm.univ 0

-- Flat induction with a named dependent family. The telescope is
-- x, c, C, A. Branch c a returns C (mod flat a), not C x.
private def inputs : Telescope :=
  [(.id, .pi .flat (q 1) (.app .id (q 1) (.intro .flat (q 0)))),
   (.id, .pi .id (.box .flat (q 0)) small), (.flat, small)]

private def neutral : Telescope := (.id, .box .flat (q 2)) :: inputs
private def supplied : Telescope := (.flat, q 2) :: inputs
private def motive := Tm.app .id (q 3) (q 0)
private def branch := Tm.app .flat (q 2) (q 0)
private def inductionOn (v : Tm) := Tm.letM .id .flat (q 3) motive v branch
private def result (v : Tm) := Tm.app .id (q 2) v
private def boxed := Tm.intro .flat (q 0)
private def redex := inductionOn boxed
private def reduced := Tm.app .flat (q 1) (q 0)

example : ok neutral (inductionOn (q 0)) (result (q 0)) = true := rfl
example : ok neutral (.letM .id .flat (q 3) ((result (q 0)).ren Nat.succ) (q 0) branch)
    (result (q 0)) = false := rfl
example : ok neutral (inductionOn (q 0)) (result boxed) = false := rfl
example : verify supplied redex reduced (result boxed) = true := rfl
example : ok supplied reduced (result boxed) = true := rfl
example : verify supplied redex (.app .id (q 1) (q 0)) (result boxed) = false := rfl
example : ok neutral (.letM .flat .flat (q 3) motive (q 0) branch) (result (q 0)) = false := rfl
example : ok neutral (.letM .id .sharp (q 3) motive (q 0) branch) (result (q 0)) = false := rfl
example : ok neutral (.letM .id .flat (q 3) motive (q 0) (.app .id (q 2) (q 0)))
    (result (q 0)) = false := rfl

private def ordinary : Telescope := [(.id, q 0), (.flat, small)]
private def crisp : Telescope := [(.flat, q 0), (.flat, small)]
private def flat := Tm.box .flat (q 1)
example : ok ordinary (q 0) (q 1) = true := rfl
example : ok ordinary boxed flat = false := rfl
example : ok crisp boxed flat = true := rfl
example : ok crisp (q 0) (q 1) = true := rfl
example : ok ordinary (.intro .sharp boxed) (.box .sharp flat) = true := rfl
example : ok ordinary (.intro .flat (.intro .sharp (q 0))) (.box .flat (.box .sharp (q 1))) =
    false := rfl
example : ok [(.flat, q 0), (.id, small)] (q 0) (q 1) = false := rfl
example : ok neutral (extract .id .flat (q 3) (q 0)) (q 3) = true := rfl
example : verify crisp (extract .id .flat (q 1) boxed) (q 0) (q 1) = true := rfl
example : leftAdjoint .flat = none := rfl

-- Iterated opposite with a neutral and with an introduced scrutinee.
private def twice (v : Tm) :=
  Tm.letM .id .op (.box .op (q 1)) (q 2) v (extract .op .op (q 2) (q 0))
private def opInput : Telescope := [(.id, .box .op (.box .op (q 0))), (.id, small)]
private def opArg := Tm.intro .op (q 0)
private def middle := extract .op .op (q 1) opArg
example : ok opInput (twice (q 0)) (q 1) = true := rfl
example : verify ordinary (twice (.intro .op opArg)) middle (q 1) = true := rfl
example : verify ordinary middle (q 0) (q 1) = true := rfl
example : ok ordinary opArg (.box .op (q 1)) = false := rfl
example : ok opInput (.letM .id .op (.box .op (q 1)) (q 2) (q 0)
    (extract .id .op (q 2) (q 0))) (q 1) = false := rfl

-- Even when each variable is visible now, replacement must still
-- respect the locks below the current node.
private def D := extend empty .flat .unitType
private def E := extend empty .id .unitType
example : infer E (q 0) = some .unitType := rfl
example : ¬Admissible D E Tm.var := by
  intro h
  have bad := (h .flat 0 .unitType rfl).synthesized
  contradiction

example : infer empty (.intro .flat .unit) = some (.box .flat .unitType) :=
  infer_subst (Γ := D) (t := boxed) (A := .box .flat .unitType) rfl
    (Admissible.one (m := .flat) (A := .unitType) Has.unit)

-- The comparison checks modes even for closed terms, when no variable
-- lookup distinguishes them. Both inputs typecheck separately.
private def fn (m : Mode) := Tm.pi m .unitType .unitType
private def sum (m : Mode) := Tm.sigma m .unitType .unitType
private def ident (m : Mode) := Tm.lam m .unitType (q 0)
private def pairOf (m : Mode) := Tm.pair m .unitType .unitType .unit .unit
private def apply (m : Mode) := Tm.app m (ident m) .unit
example : ok [] (fn .flat) small = true := rfl
example : ok [] (fn .id) small = true := rfl
example : verify [] (fn .flat) (fn .id) small = false := rfl
example : ok [] (sum .flat) small = true := rfl
example : ok [] (sum .id) small = true := rfl
example : verify [] (sum .flat) (sum .id) small = false := rfl
example : ok [] (ident .flat) (fn .flat) = true := rfl
example : ok [] (ident .flat) (fn .id) = false := rfl
example : ok [] (pairOf .flat) (sum .flat) = true := rfl
example : ok [] (pairOf .flat) (sum .id) = false := rfl
example : verify [] (apply .flat) .unit .unitType = true := rfl
example : verify [] (apply .id) .unit .unitType = true := rfl
example : verify [] (apply .flat) (apply .id) .unitType = false := rfl
example : verify [] (.app .id (ident .flat) .unit) .unit .unitType = false := rfl
example : ok [] (extract .id .sharp .unitType (.intro .sharp .unit)) .unitType = false := rfl
example : ok [] (extract .flat .sharp .unitType (.intro .sharp .unit)) .unitType = true := rfl
example : ok [] (.intro .sharp (extract .flat .sharp .unitType (.intro .sharp .unit)))
    (.box .sharp .unitType) = true := rfl

private def fixedLet (m : Mode) := Tm.letM .id m .unitType .unitType (.intro m .unit) .unit
example : ok [] (fixedLet .id) .unitType = true := rfl
example : ok [] (fixedLet .flat) .unitType = true := rfl
example : verify [] (fixedLet .id) (fixedLet .flat) .unitType = false := rfl
example : verify [] (.letM .id .flat .unitType .unitType (.intro .id .unit) .unit)
    .unit .unitType = false := rfl
example : ok ordinary (.pi .id (q 1) (q 2)) small = true := rfl
example : ok ordinary (.pi .flat (q 1) (q 2)) small = true := rfl
example : ok [(.id, small)] (.pi .id (q 0) (q 1)) small = true := rfl
example : ok [(.id, small)] (.pi .flat (q 0) (q 1)) small = false := rfl
example : ok [(.id, small)] (.sigma .flat (q 0) (q 1)) small = false := rfl
example : ok [(.id, small)] (.lam .flat (q 0) (q 0)) (.pi .flat (q 0) (q 1)) = false := rfl
example : ok ordinary (.pair .id (q 1) .unitType (q 0) .unit) (.sigma .id (q 1) .unitType) = true := rfl
example : ok ordinary (.pair .flat (q 1) .unitType (q 0) .unit) (.sigma .flat (q 1) .unitType) = false := rfl

-- Independent locks on the coordinate, the face and the ordinary slot.
private def localSlot {α} (m : Mode) (a : α) : Layer α
  | 0 => some ⟨m, .id, a⟩
  | _ => none
private def G (i p x : Mode) : Context :=
  ⟨localSlot i .interval, localSlot p (.le (.var 0) .one), localSlot x .unitType⟩
private def inverted := Atom.le .zero (.coord 0 true)
example : (G .op .op .id).oppositeFace 0 = some inverted := rfl
example : (G .id .op .op).oppositeFace 0 = none := rfl
example : (G .op .id .op).oppositeFace 0 = none := rfl
example : infer ((G .op .op .id).lock .op).terms (q 0) = none := rfl
example : infer ((G .op .op .op).lock .op).terms (q 0) = some .unitType := rfl
example : infer (((G .op .op .id).lock .op).lock .op).terms (q 0) = some .unitType := rfl
example : (Atom.eq (.coord 0 false) .one).inv = .eq .zero (.coord 0 true) := rfl
example : Point.zero.flip = .one := rfl
example : Point.one.flip = .zero := rfl

end LockTests

#print axioms RzkCore.Modal.Mode.right
#print axioms RzkCore.Modal.Mode.assoc
#print axioms RzkCore.Modal.Mode.mono
#print axioms RzkCore.Modal.Mode.outer
#print axioms RzkCore.Modal.Mode.trans
#print axioms RzkCore.Modal.Tm.ren_comp
#print axioms RzkCore.Modal.Tm.sub_ren
#print axioms RzkCore.Modal.Tm.ren_sub
#print axioms RzkCore.Modal.Tm.sub_comp
#print axioms RzkCore.Modal.Tm.sub_as_ren
#print axioms RzkCore.Modal.Tm.sub_id
#print axioms RzkCore.Modal.Tm.shift_up
#print axioms RzkCore.Modal.Tm.single_sub
#print axioms RzkCore.Modal.Tm.open_sub
#print axioms RzkCore.Modal.Tm.open_single
#print axioms RzkCore.Modal.Layer.lock_id
#print axioms RzkCore.Modal.Layer.lock_comp
#print axioms RzkCore.Modal.Layer.relax
#print axioms RzkCore.Modal.read_zero
#print axioms RzkCore.Modal.read_succ
#print axioms RzkCore.Modal.Context.lock_comp
#print axioms RzkCore.Modal.Admissible.under
#print axioms RzkCore.Modal.Has.map
#print axioms RzkCore.Modal.Renames.valid
#print axioms RzkCore.Modal.Renames.under
#print axioms RzkCore.Modal.Renames.bind
#print axioms RzkCore.Modal.Has.weaken
#print axioms RzkCore.Modal.Admissible.bind
#print axioms RzkCore.Modal.Has.subst
#print axioms RzkCore.Modal.Has.relax
#print axioms RzkCore.Modal.Admissible.one
#print axioms RzkCore.Modal.Step.preserve
#print axioms RzkCore.Modal.Step.subst
#print axioms RzkCore.Modal.level_iff
#print axioms RzkCore.Modal.infer_sound
#print axioms RzkCore.Modal.build_sound
#print axioms RzkCore.Modal.Comparison.typed
#print axioms RzkCore.Modal.Comparison.subst
#print axioms RzkCore.Modal.step_sound
#print axioms RzkCore.Modal.verify_sound
#print axioms RzkCore.Modal.Point.flip_flip
#print axioms RzkCore.Modal.Point.flip_check
#print axioms RzkCore.Modal.Atom.inv_inv
#print axioms RzkCore.Modal.Atom.inv_check
#print axioms RzkCore.Modal.Context.double_op
#print axioms RzkCore.Modal.Context.oppositeFace_checked
#print axioms RzkCore.Modal.Has.synthesized
#print axioms RzkCore.Modal.infer_subst
#print axioms RzkCore.Modal.extract_typed
#print axioms RzkCore.Modal.extract_locked
#print axioms RzkCore.Modal.extract_beta
#print axioms RzkCore.verifyTopeCert_sound
