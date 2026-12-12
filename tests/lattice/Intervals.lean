import RzkCore.LatticeInterval

open RzkCore RzkCore.MixedInterval

namespace IntervalTests

private def Γ : Ctx := [.aux, .aux, .aux, .two, .two]
private def x := Term.var 0
private def y := Term.var 1
private def z := Term.var 2
private def u := Term.var 3
private def v := Term.var 4

private def equal (a b : Term) (p r : Rule) := verify Γ [] ⟨.aux, a, b⟩ .eq (.eq p r)

example : equal (.inf x (.sup x y)) x (.infL .refl) (.glb .refl (.supL .refl)) = true := rfl
example : equal (.sup x (.inf x y)) x (.lub .refl (.infL .refl)) (.supL .refl) = true := rfl
example : equal (.inf x (.sup x y)) y (.infL .refl) (.glb .refl (.supL .refl)) = false := rfl
example : equal (.sup x y) (.sup y x) (.lub (.supR .refl) (.supL .refl))
    (.lub (.supR .refl) (.supL .refl)) = true := rfl

private def back : Rule :=
  .lub (.glb (.infL .refl) (.infR (.supL .refl))) (.glb (.infL .refl) (.infR (.supR .refl)))
example : equal (.inf x (.sup y z)) (.sup (.inf x y) (.inf x z)) .distribute back = true := rfl
example : equal (.inf x (.sup y z)) (.sup (.inf x y) (.inf y z)) .distribute back = false := rfl
example : equal (.inf x (.sup y z)) (.sup (.inf x y) (.inf x z)) .distribute .refl = false := rfl

example : check Γ .two (.inf u (.sup u v)) = true := rfl
example : check Γ .aux (.inf (.incl u) x) = true := rfl
example : check Γ .aux (.inf u x) = false := rfl
example : check Γ .two x = false := rfl
example : check Γ .two (.bot .aux) = false := rfl
example : check Γ .two (.incl u) = false := rfl
example : check Γ .aux (.incl x) = false := rfl
example : check Γ .aux (.incl (.var 5)) = false := rfl
example : verify Γ [] ⟨.aux, .incl (.bot .two), .bot .aux⟩ .eq same = true := rfl
example : verify Γ [] ⟨.aux, .incl (.top .two), .top .aux⟩ .eq same = true := rfl
example : verify Γ [] ⟨.aux, .incl (.bot .two), .top .aux⟩ .eq same = false := rfl
example : verify Γ [] ⟨.aux, .incl (.inf u v), .inf (.incl u) (.incl v)⟩ .eq same = true := rfl
example : verify Γ [] ⟨.aux, .incl (.sup u v), .sup (.incl u) (.incl v)⟩ .eq same = true := rfl
example : verify Γ [] ⟨.aux, .incl (.sup u v), .inf (.incl u) (.incl v)⟩ .eq same = false := rfl

private def faces : Faces := [⟨.aux, x, .incl u⟩, ⟨.two, u, v⟩]
private def bound : Comparison := ⟨.aux, x, .incl v⟩
private def chain : Certificate := .le (.cut (.var 3) (.hyp 0) (.hyp 1))

example : verify Γ faces bound .le chain = true := rfl
example : verify Γ faces bound .eq chain = false := rfl
example : verify Γ faces bound .le (.le (.cut (.var 3) (.hyp 1) (.hyp 0))) = false := rfl
example : verify Γ faces bound .le (.le (.hyp 2)) = false := rfl
example : verify Γ [⟨.two, x, u⟩, ⟨.two, u, v⟩] bound .le chain = false := rfl
example : verify Γ [] ⟨.aux, .bot .aux, .top .aux⟩ .le
    (.le (.cut (.var 1) .low .high)) = true := rfl
example : verify Γ [] ⟨.aux, .bot .aux, .top .aux⟩ .le
    (.le (.cut (.var 5) .low .high)) = false := rfl

private def σ : Subst [.two, .aux] Γ where
  term i := if i < 3 then .sup (.var 1) (.incl (.var 0)) else .inf (.var 0) (.top .two)
  typed := by
    intro i k e
    apply check_sound
    rcases i with _|_|_|_|_|i
    all_goals simp [Γ] at e
    all_goals subst k; rfl

example : Entails.{0} [.two, .aux] (faces.map (Comparison.subst σ.term))
    ⟨.aux, .sup (.var 1) (.incl (.var 0)), .incl (.inf (.var 0) (.top .two))⟩ .le :=
  (verify_sound (Γ := Γ) (Φ := faces) (q := bound) (rel := .le) (c := chain) rfl).subst σ

example : verify Γ [] ⟨.two, u, v⟩ .cover .total = true := rfl
example : verify Γ [] ⟨.two, .inf u v, .sup u v⟩ .cover .total = true := rfl
example : verify Γ [] ⟨.two, x, y⟩ .cover .total = false := rfl
example : verify Γ [] ⟨.aux, x, y⟩ .cover .total = false := rfl
example : verify Γ [] ⟨.aux, x, .incl v⟩ .cover .total = false := rfl
example : verify Γ [] ⟨.aux, x, y⟩ .le .total = false := rfl
example : TopeEntails (forgetAux Γ) [] (.disj (.le (.var 3) (.var 4)) (.le (.var 4) (.var 3))) :=
  directed_cover (Φ := []) (c := .total) (x := u) (y := v) rfl rfl rfl

end IntervalTests

#print axioms RzkCore.MixedInterval.check_sound
#print axioms RzkCore.MixedInterval.Typed.checked
#print axioms RzkCore.MixedInterval.Typed.unique
#print axioms RzkCore.MixedInterval.Typed.subst
#print axioms RzkCore.MixedInterval.Typed.directed
#print axioms RzkCore.MixedInterval.Subst.sorted
#print axioms RzkCore.MixedInterval.Term.eval_subst
#print axioms RzkCore.MixedInterval.Rule.sound
#print axioms RzkCore.MixedInterval.Comparison.checked
#print axioms RzkCore.MixedInterval.verify_sound
#print axioms RzkCore.MixedInterval.Entails.subst
#print axioms RzkCore.MixedInterval.Square.separates
#print axioms RzkCore.MixedInterval.Square.no_cover
#print axioms RzkCore.MixedInterval.Square.rejected
#print axioms RzkCore.MixedInterval.incl_bot
#print axioms RzkCore.MixedInterval.incl_top
#print axioms RzkCore.MixedInterval.incl_inf
#print axioms RzkCore.MixedInterval.incl_sup
#print axioms RzkCore.MixedInterval.incl_le
#print axioms RzkCore.MixedInterval.project_typed
#print axioms RzkCore.MixedInterval.directed_replay
#print axioms RzkCore.MixedInterval.directed_cover
#print axioms RzkCore.verifyTopeCert_sound
