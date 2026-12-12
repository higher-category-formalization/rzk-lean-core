import RzkCore.OrderedReplay

open RzkCore RzkCore.Modal RzkCore.FullVerify
open RzkCore.Modal.Conversion

namespace ModalBindersTests

private def U := Tm.univ 0
private def x := Tm.var 0
private def y := Tm.var 1
private def z := Tm.var 2
private def s := Tm.var 3
private def d := Tm.var 4
private def beta (A a : Tm) := Tm.app .id (.lam .id A x) a
private def extract (A a : Tm) := Tm.letM .id .flat A (A.ren Nat.succ) (.intro .flat a) x
private def fiber (P a : Tm) := Tm.app .id P (.intro .flat a)

-- binder-pi.rzk and binder-sigma.rzk, newest first: z, Q, P, D.
-- Inside the binder the variables are x, z, Q, P, D. Inside the
-- congruence body they are the hole, x, z, Q, P, D.
private def locals : Telescope :=
  [(.flat,z), (.id,.pi .id (.box .flat y) U), (.id,.pi .id (.box .flat x) U), (.flat,U)]
private def pi := Tm.pi .flat s
private def sigma := Tm.sigma .flat s
private def left := fiber s (beta d x)
private def right := fiber s (extract d x)
private def change (D P : Tm) : Trace :=
  .congr .flat (beta D x) (extract D x) D (fiber P x) (.trans x .step (.symm .step))
private def body := change d d

private def test := Conversion.verify 2 locals
#guard test (pi left) (pi right) U (.pi body)
#guard test (sigma left) (sigma right) U (.sigma body)
#guard !test (pi left) (pi right) U (.sigma body)
#guard !test (sigma left) (sigma right) U (.pi body)
#guard !test (pi left) (sigma right) U (.pi body)
#guard !test (pi left) (pi right) U (.pi .step)
#guard !test (sigma left) (sigma right) U (.sigma .step)
#guard !test (pi left) (pi right) (.univ 1) (.pi body)
#guard !test (sigma left) (sigma right) (.univ 1) (.sigma body)

-- Each altered endpoint is itself well formed. Change only the family
-- to Q or replace the bound x by the fixed z.
private def other := fiber z (extract d x)
private def fixed := fiber s (extract d y)
#guard test (pi other) (pi other) U (.pi .step)
#guard test (sigma other) (sigma other) U (.sigma .step)
#guard !test (pi left) (pi other) U (.pi body)
#guard !test (sigma left) (sigma other) U (.sigma body)
#guard test (pi fixed) (pi fixed) U (.pi .step)
#guard test (sigma fixed) (sigma fixed) U (.sigma .step)
#guard !test (pi left) (pi fixed) U (.pi body)
#guard !test (sigma left) (sigma fixed) U (.sigma body)

-- Even recording z in the right hole cannot make both reductions end at x.
private def wrongMiddle := Trace.congr .flat (beta d x) (extract d y) d (fiber d x)
  (.trans x .step (.symm .step))
#guard !test (pi left) (pi fixed) U (.pi wrongMiddle)
#guard !test (sigma left) (sigma fixed) U (.sigma wrongMiddle)

-- Hold the body constant so changing the binder alone preserves typing.
private def constBody := fiber s y
private def same (mk : Mode → Tm → Tm → Tm) (tr : Trace) (m : Mode) (D : Tm) :=
  test (mk m D constBody) (mk m D constBody) U tr
#guard same .pi (.pi .step) .flat s
#guard same .pi (.pi .step) .id s
#guard same .pi (.pi .step) .flat .unitType
#guard same .sigma (.sigma .step) .flat s
#guard same .sigma (.sigma .step) .id s
#guard same .sigma (.sigma .step) .flat .unitType
#guard !test (pi constBody) (.pi .id s constBody) U (.pi .step)
#guard !test (sigma constBody) (.sigma .id s constBody) U (.sigma .step)
#guard !test (pi constBody) (.pi .flat .unitType constBody) U (.pi .step)
#guard !test (sigma constBody) (.sigma .flat .unitType constBody) U (.sigma .step)

-- Both domains live in U₁. The innermost body comparison
-- still runs at U₀. The inner binder must not capture the outer variable.
private def nested (B : Tm) := Tm.pi .id U (.sigma .id U B)
private def closed := Conversion.verify 2 []
#guard closed (nested (beta U y)) (nested y) (.univ 1) (.pi (.sigma .step))
#guard closed (nested x) (nested x) (.univ 1) (.pi (.sigma .step))
#guard !closed (nested (beta U y)) (nested x) (.univ 1) (.pi (.sigma .step))
#guard !closed (nested (beta U y)) (nested y) U (.pi (.sigma .step))

-- Substitution for an outer type variable lifts the replacement twice.
private def weakened (A : Tm) := (A.ren Nat.succ).ren Nat.succ
example {Γ : Ctx} {A : Tm} (a : Has (Layer.lock Γ .id) A U)
    (p : EqAt (extend Γ .id U) (nested (beta U z)) (nested z) (.univ 1)) :
    EqAt Γ (nested (beta U (weakened A))) (nested (weakened A)) (.univ 1) :=
  p.subst (.one a)

-- A hidden intermediate uses U₁ as a domain. Both endpoints fit at two.
private def high := Tm.app .id (.lam .id (.univ 1) (right.ren Nat.succ)) U
#guard Conversion.verify 3 locals (pi high) (pi right) U (.pi .step)
#guard Conversion.verify 3 locals (sigma right) (sigma high) U (.sigma (.symm .step))
#guard !test (pi high) (pi right) U (.pi .step)
#guard !test (sigma right) (sigma high) U (.sigma (.symm .step))
private def detour := Trace.trans right body (.trans high (.symm .step) .step)
#guard !test (pi left) (pi right) U (.pi detour)
#guard !test (sigma left) (sigma right) U (.sigma detour)
#guard Conversion.verify 3 locals (pi left) (pi right) U (.pi detour)
#guard Conversion.verify 3 locals (sigma left) (sigma right) U (.sigma detour)

-- Add a subject a at the source type, exactly as in the Rzk ascriptions.
private def ann (mk : Tm → Tm) (tr : Trace → Trace) : Ascription :=
  ⟨(.id,mk left) :: locals, .id, x, (mk right).ren Nat.succ, 0, tr (change (.var 5) (.var 5))⟩
private def L (h : Nat) : UniverseLimits := ⟨0, fun _ => 0, h⟩
private def stream (h : Nat) : List (Ordered.Command (L h)) :=
  [.ascribe (ann pi .pi), .ascribe (ann sigma .sigma),
   .convert locals (pi left) (pi right) U (.pi body),
   .convert locals (sigma left) (sigma right) U (.sigma detour)]
#guard (ann pi .pi).verify 2
#guard (ann sigma .sigma).verify 2
#guard (Ordered.run [] (stream 3)).toOption.map (fun (_, rs) => Ordered.lookups (stream 3) rs) =
  some []
#guard (match Ordered.run [] (stream 2) with | .error e => some e | _ => none) =
  some (.locked .comparison)

#print axioms EqAt.typed
#print axioms EqAt.subst
#print axioms Bounded.eqAt
#print axioms Bounded.safe
#print axioms Bounded.availableType
#print axioms Conversion.check_sound
#print axioms Conversion.verify_sound
#print axioms Ascription.verify_sound
#print axioms Ordered.CheckedAt.conversions
#print axioms Ordered.CheckedAt.project
#print axioms Ordered.run_sound

end ModalBindersTests
