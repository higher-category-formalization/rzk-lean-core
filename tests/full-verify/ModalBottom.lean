import RzkCore.OrderedReplay

open RzkCore RzkCore.Modal RzkCore.FullVerify
open RzkCore.MixedInterval RzkCore.FullVerify.Mixed

namespace ModalBottomTests

private def diagnostic (s : Bottom) (h := 2) :=
  match Bottom.verify h s with
  | .error e => some e
  | .ok _ => none

private def base (m : Mode) (p : Formula) : Bottom := ⟨[], [], m, p, .top, .unitType⟩
private def live : Option Locked.Error := some (.split .coverage)
private def modes : List Mode := [.id, .op, .flat, .sharp]

-- An outer contradiction survives every lock. The local hypothesis
-- has not crossed a lock, even inside an already sharp context.
#guard modes.all fun m => (diagnostic (base m .bot)).isNone
#guard modes.all fun m => decide (diagnostic (base m .top) = live)
#guard modes.all fun m => (diagnostic {base m .top with premise := .bot}).isNone
#guard modes.all fun m => decide (diagnostic {base m .top with premise := .sharp .bot} = live)
private def tagged (m : Mode) := base m (.sharp .bot)
#guard diagnostic (tagged .id) = live
#guard diagnostic (tagged .op) = live
#guard diagnostic (tagged .flat) = live
#guard diagnostic (tagged .sharp) = none
#guard diagnostic (tagged (.comp .sharp .flat)) = none
#guard diagnostic (tagged (.comp .flat .sharp)) = live
#guard diagnostic (tagged (.comp .op .sharp)) = none

private def clash (k : Kind) := Formula.atom ⟨.eq, k, .bot k, .top k⟩
private def reverseClash := Formula.atom ⟨.eq, .two, .top .two, .bot .two⟩
#guard diagnostic (base .sharp (.sharp (.sharp .bot))) = none
#guard diagnostic (base .op (.sharp (.sharp .bot))) = live
#guard diagnostic (base .sharp (.sharp (.sharp (clash .two)))) = none
#guard diagnostic (base .sharp (.either (.sharp .bot) .bot)) = none
#guard diagnostic (base .flat (clash .two)) = none
#guard diagnostic (base .flat (.sharp (clash .two))) = live
#guard diagnostic (base .id (.both (.sharp (clash .two)) .top)) = live
private def branches (p : Formula) :=
  Formula.sharp (.either (clash .two) (.either (clash .aux) p))
#guard diagnostic (base .sharp (branches reverseClash)) = none
#guard diagnostic (base .id (branches reverseClash)) = live
#guard diagnostic (base .sharp (branches .top)) = live
#guard diagnostic (base .id (.either .top .bot)) = live
#guard diagnostic (base .id (.either .bot .top)) = live
#guard diagnostic (base .id (.both (.sharp .bot) (clash .two))) = none
#guard diagnostic (base .id (.both (clash .two) (.sharp .bot))) = none
#guard diagnostic (base .id (.both (.sharp .bot) .top)) = live
#guard diagnostic (base .id (.atom ⟨.le, .two, .bot .two, .top .two⟩)) = live

-- No implication to Guard.bot on arbitrary probes follows from this clash.
example : ¬ Guard.Includes .id (clash .two).guard .bot := by
  intro e
  exact Bool.false_ne_true (e [] (by intro h; contradiction) rfl)

-- Both formulas must be well sorted and accessible at introduction,
-- including unused conjuncts. A sharper lock cannot repair outer scope.
private def condition := endpoint .two 0 true
private def ctx (b m : Mode) (p q : Formula) : Bottom :=
  ⟨[], [(b,.two)], m, p, q, .unitType⟩
#guard diagnostic (ctx .id .sharp (.both .bot condition) .top) = none
#guard diagnostic (ctx .sharp .sharp (.both .bot condition) .top) = some .context
#guard diagnostic (ctx .sharp .sharp .bot condition) = none
#guard diagnostic (ctx .sharp .id .bot condition) = some .context
#guard diagnostic (ctx .id .flat .bot condition) = some .context
#guard diagnostic (ctx .flat .flat .bot condition) = none
#guard diagnostic (ctx .id .id .bot (endpoint .aux 0 true)) = some .context
#guard diagnostic (ctx .id .id .bot (endpoint .two 1 true)) = some .context

-- A false restriction never grants access to an ill-formed target.
private def dependent (m : Mode) : Bottom :=
  ⟨[(.sharp, .univ 0)], [], m, .bot, .top, .var 0⟩
#guard diagnostic (dependent .sharp) = none
#guard diagnostic (dependent .id) = some (.split .formation)
#guard diagnostic (dependent .sharp) 1 = some .height
#guard diagnostic {base .id .bot with target := .unit} = some (.split .formation)
#guard diagnostic {base .id .bot with locals := [(.id,.unit)]} = some .context
#guard diagnostic (base .id .bot) 1 = none
#guard diagnostic (base .id .bot) 0 = some .height

-- The result lives in universe zero. Its discarded argument still
-- requires a classifier at level two.
private def discard := {base .id .bot with
  target := .app .id (.lam .id (.univ 1) .unitType) (.univ 0)}
#guard diagnostic discard 3 = none
#guard diagnostic discard 2 = some .height

#print axioms Bottom.verify
#print axioms Bottom.verify_sound
#print axioms Bottom.Valid.scoped
#print axioms Bottom.Valid.point
#print axioms Bottom.Valid.probe

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def program (s : Bottom) : List (Ordered.Command L) :=
  [.bottom (tagged .sharp), .bottom s, .compare [] .unit .unit .unitType]
private def result (s : Bottom) :=
  match Ordered.run [] (program s) with
  | .ok (_, reports) => Except.ok (Ordered.lookups (program s) reports)
  | .error e => Except.error e

#guard (result (dependent .sharp)).toOption = some []
#guard (result (base .op (clash .aux))).toOption = some []
private def failure (s : Bottom) :=
  match result s with
  | .ok _ => none
  | .error e => some e
#guard failure (tagged .flat) = some (.locked (.split .coverage))
#guard failure discard = some (.locked .height)
#guard failure (dependent .id) = some (.locked (.split .formation))

example {cs : List (Ordered.Command L)} {ds rs} {s : Bottom}
    (ok : Ordered.run [] cs = .ok (ds, rs)) (mem : Ordered.Command.bottom s ∈ cs) :
    Bottom.Valid L.height s :=
  Ordered.CheckedAt.bottoms (Ordered.run_sound ok).ordered mem

#print axioms Ordered.CheckedAt.bottoms
#print axioms Ordered.run_sound

end ModalBottomTests
