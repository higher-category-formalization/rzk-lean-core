import RzkSource.C1.YonedaEvaluation
/-! A bounded C1 formation certificate for the actual moving dependent hom
from Rzk sHoTT §8, with the ordered guard patches, open ambient family C, and
free ordinary x distinct from the distinguished a. It does not postulate a
proof of covariance or use the historical elaborator. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify RzkSource.C1
namespace QHU
open PlainHom (leaf prepend)
local infixr:65 " ::ᶠ " => prepend
private def varAt {Γ : Block k n} (h : Forest [.valid Γ]) (i : Fin n) :
    Forest [.typing Γ (.var i) (Γ.lookup i).type] := .cons (.lookup i) h .nil
private def extend {Γ : Block k n} {A : TypeAt k n u} (h : Forest [.valid Γ])
    (hA : Forest [.form Γ A]) : Forest [.valid (Γ.snoc A)] := .cons .snoc (h ::ᶠ hA) .nil
abbrev cx (l m : Nat) := (YonedaEvaluation.context l m).snoc (YonedaEvaluation.obj l 0 2)
abbrev cf (l m : Nat) := (cx l m).snoc (.extension (YonedaEvaluation.hom l 1 (.var (3 : Fin 4))))
abbrev cu (l m : Nat) := (cf l m).snoc (YonedaEvaluation.value l m 2 (.var (1 : Fin 5)))
abbrev cv (l m : Nat) := (cu l m).snoc (YonedaEvaluation.value l m 3 (.var (3 : Fin 6)))
def validF (l m : Nat) : Forest [.valid (cf l m)] :=
  let h := YonedaEvaluation.validContext l m
  extend (extend h (.cons .elForm (varAt h 0) .nil)) (YonedaEvaluation.homForm l m)
def validU (l m : Nat) : Forest [.valid (cu l m)] :=
  let h := validF l m
  extend h (.cons .elForm (.cons .app (h ::ᶠ varAt h 2 ::ᶠ varAt h 1) .nil) .nil)
def yForm (l m : Nat) : Forest [.form (cu l m) (YonedaEvaluation.value l m 3 (.var (3 : Fin 6)))] :=
  let h := validU l m
  .cons .elForm (.cons .app (h ::ᶠ varAt h 2 ::ᶠ varAt h 3) .nil) .nil
def validV (l m : Nat) : Forest [.valid (cv l m)] := extend (validU l m) (yForm l m)
abbrev ambient (l m : Nat) (φ : Tope 1) : Block 1 7 := {PlainHom.domain (cv l m) with guard := φ}
abbrev A (l k : Nat) : TypeAt k 7 l := .el l (.var (0 : Fin 7))
abbrev hom (l k : Nat) : Label k 7 1 l := PlainHom.label (A l k) (.var (1 : Fin 7)) (.var (3 : Fin 7))
abbrev C (l m k : Nat) : Binder IntervalExpr Tope (root k 7) l (m+1) :=
  .mk (A l k) (.universe m)
abbrev tuple : ShapeTuple 1 1 := fun _ => .coord (0 : Fin 1)
abbrev ft (l : Nat) : Term 1 7 := .eval (hom l 1) (.var (4 : Fin 7)) tuple
abbrev V (l m : Nat) (x : Term 1 7) : TypeAt 1 7 m := .el m (.app (C l m 1) (.var (2 : Fin 7)) x)
def label (l m : Nat) : Label 0 7 1 m := .mk 1 .top (V l m (ft l))
  (.cons (PlainHom.zeroFace 0) (.var (5 : Fin 7)) (.cons (PlainHom.oneFace 0) (.var (6 : Fin 7)) .nil)) .plain
private def hf {l m : Nat} {φ : Tope 1} (h : Forest [.valid (ambient l m φ)]) :
    Forest [.typing (ambient l m φ) (.var (4 : Fin 7)) (.extension (hom l 1))] := varAt h 4
private def nested {l m : Nat} {φ : Tope 1} (h : Forest [.valid (ambient l m φ)]) :
    Forest [.form (ambient l m φ) (.extension (hom l 1))] :=
  let d := PlainHom.validDomain h
  let both := PlainHom.validOverlap h
  PlainHom.form (.cons .elForm (varAt d 0) .nil)
    (varAt (PlainHom.validStart h) 1) (varAt (PlainHom.validFinish h) 3) (varAt both 1) (varAt both 3)
private def carrier {l m : Nat} {φ : Tope 1} (h : Forest [.valid (ambient l m φ)]) :
    Forest [.form (ambient l m φ) (V l m (ft l))] :=
  let arg : Forest [.typing (ambient l m φ) (ft l) (A l 1)] :=
    .cons .eval (nested h ::ᶠ hf h ::ᶠ leaf .entails ::ᶠ .cons .elForm (varAt h 0) .nil) .nil
  .cons .elForm (.cons .app (h ::ᶠ varAt h 2 ::ᶠ arg) .nil) .nil
private def patch {l m : Nat} {φ : Tope 1} (h : Forest [.valid (ambient l m φ)])
    (x v : Fin 7) (vty : Forest [.typing (ambient l m φ) (.var v) (V l m (.var x))])
    (atFace : Forest [.termEq (ambient l m φ) (ft l) (.var x) (A l 1)]) :
    Forest [.typing (ambient l m φ) (.var v) (V l m (ft l))] :=
  let eq : Forest [.typeEq (ambient l m φ) (V l m (ft l)) (V l m (.var x))] :=
    .cons .elEq (.cons .appEq (h ::ᶠ .cons .reflTerm (varAt h 2) .nil ::ᶠ atFace) .nil) .nil
  .cons .convert (vty ::ᶠ .cons .symmType eq .nil ::ᶠ carrier h) .nil
private def left {l m : Nat} {φ : Tope 1} (h : Forest [.valid (ambient l m φ)]) (request : Nat) :=
  patch h 1 5 (varAt h 5) (PlainHom.fromStart tuple request h (hf h))
private def right {l m : Nat} {φ : Tope 1} (h : Forest [.valid (ambient l m φ)]) (request : Nat) :=
  patch h 3 6 (varAt h 6) (PlainHom.fromFinish tuple request h (hf h))
def formation (l m first last : Nat) : Forest [.form (cv l m) (.extension (label l m))] :=
  let h := validV l m
  let both := PlainHom.validOverlap h
  let eq : Forest [.termEq (PlainHom.overlap (cv l m)) (.var (5 : Fin 7)) (.var (6 : Fin 7)) (V l m (ft l))] :=
    .cons .falseTermEq (left both first ::ᶠ right both last ::ᶠ leaf .entails) .nil
  .cons .extension (carrier (PlainHom.validDomain h) ::ᶠ
    .cons .typesCons (left (PlainHom.validStart h) first ::ᶠ .cons .typesCons
    (right (PlainHom.validFinish h) last ::ᶠ leaf .typesNil) .nil) .nil ::ᶠ
    .cons .overlapsCons (.cons .rowCons (eq ::ᶠ leaf .rowNil) .nil ::ᶠ
      .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil) .nil ::ᶠ leaf .plain) .nil
abbrev sigma (l m : Nat) : TypeAt 0 6 (max m m) :=
  .sigma (.mk (YonedaEvaluation.value l m 3 (.var (3 : Fin 6))) (.extension (label l m)))
def cert (l m first last : Nat) : Forest [.valid (cu l m), .form (cu l m) (sigma l m)] :=
  validU l m ::ᶠ .cons .sigma (yForm l m ::ᶠ formation l m first last) .nil
theorem good (l m : Nat) : ((cert l m 0 1).replay).isSome = true := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))
theorem bad (l m : Nat) : ((cert l m 0 0).replay).isSome = false := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``false))
theorem checked (l m : Nat) : CheckedForm (cu l m) (sigma l m) :=
  let h := ((cert l m 0 1).replay.get (good l m)).down
  ⟨h.1,h.2.1⟩
#print axioms checked
#print axioms bad
end QHU
