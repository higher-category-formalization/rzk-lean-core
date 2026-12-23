import QHW
/-! The actual identity dependent lift in the open fixed-a covariance context:
the base arrow is the constant extension at a, and the lift is the constant
extension at u. Its moving carrier C(id(a)(t)) is converted to C(a) by
the raw extension β-rule, on the entire interval, not only on its faces. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QHY
abbrev same {k n : Nat} (face other : Tope k) (t : Term k n) : PatchList k n :=
  .cons face t (.cons other t .nil)
private theorem sameAt {k n : Nat} {face other φ : Tope k} {t v : Term k n} {i : Nat}
    (h : PatchAt (same face other t) i φ v) : v = t := by
  cases h with
  | first => rfl
  | next h => cases h with
              | first => rfl
              | next e => cases e
theorem constantAbs {k n d : Nat} {Γ : Block k n} {T : TypeAt (k+1) n d} {t : Term (k+1) n}
    (ht : HasType (Γ.domain 1 .top) t T) :
    HasType Γ (.abs (.mk 1 .top T (same (PlainHom.zeroFace k) (PlainHom.oneFace k) t) .plain) t)
      (.extension (.mk 1 .top T (same (PlainHom.zeroFace k) (PlainHom.oneFace k) t) .plain)) := by
  apply HasType.abs
  · apply Form.extension ht.formation
    · intro i φ v h; cases sameAt h; exact ht.restrict φ
    · intro i j φ ψ v w _ hi hj; cases sameAt hi; cases sameAt hj
      exact .refl ((ht.restrict φ).restrict ψ)
    · exact .plain
  · exact ht
  · intro i φ v h; cases sameAt h; exact .refl (ht.restrict φ)
  · exact .plain
abbrev G (l m : Nat) := (QHW.ctx l m).snoc (QHW.input l m)
abbrev A (l k : Nat) : TypeAt k 5 l := .el l (.var (0 : Fin 5))
abbrev a (k : Nat) : Term k 5 := .var (1 : Fin 5)
abbrev C (l m k : Nat) : Binder IntervalExpr Tope (root k 5) l (m+1) := .mk (A l k) (.universe m)
abbrev val (l m k : Nat) (x : Term k 5) : TypeAt k 5 m := .el m (.app (C l m k) (.var (2 : Fin 5)) x)
abbrev ident (l k : Nat) : Term k 5 := .abs (PlainHom.label (A l k) (a k) (a k)) (a (k+1))
def moving (l : Nat) : Term 1 5 := .eval (PlainHom.label (A l 1) (a 1) (a 1)) (ident l 1) QHU.tuple
abbrev L (l m : Nat) : Label 0 5 1 m := .mk 1 .top (val l m 1 (moving l))
  (same (PlainHom.zeroFace 0) (PlainHom.oneFace 0) (.var (4 : Fin 5))) .plain
def liftId (l m : Nat) : Term 0 5 := .abs (L l m) (.var (4 : Fin 5))
theorem ambient (l m : Nat) : Valid (G l m) := by
  let h := (YonedaEvaluation.checked l m).valid.snoc (QHW.covForm l m)
  exact h.snoc (.el ((h.variable (2 : Fin 4)).apply h (h.variable (1 : Fin 4))))
theorem baseId {k l : Nat} {Γ : Block k 5} (ha : HasType Γ (a k) (A l k)) :
    HasType Γ (ident l k) (.extension (PlainHom.label (A l k) (a k) (a k))) :=
  constantAbs (ha.weakenShapes .top)
theorem checked (l m : Nat) : CheckedTyping (G l m) (liftId l m) (.extension (L l m)) := by
  let g := (ambient l m).domain (arity := 1) .top
  let ha : HasType (PlainHom.domain (G l m)) (a 1) (A l 1) := g.variable (1 : Fin 5)
  have ft : TermEq (PlainHom.domain (G l m)) (moving l) (a 1) (A l 1) :=
    TermEq.computeAbs (tuple := QHU.tuple) (baseId ha) (ha.weakenShapes .top) g (by intro _ _ _; rfl)
  have hc : HasType (PlainHom.domain (G l m)) (.var (2 : Fin 5)) (.pi (C l m 1)) := g.variable (2 : Fin 5)
  let eq := TermEq.applyCongr g (TermEq.refl hc) (TermEq.symm ha ft.typings.1 ft)
  have tyEq : TypeEq (PlainHom.domain (G l m)) (val l m 1 (a 1)) (val l m 1 (moving l)) :=
    .el (.el eq.typings.1) (.el eq.typings.2) eq
  let hval : HasType (PlainHom.domain (G l m)) (.var (4 : Fin 5)) (val l m 1 (a 1)) := g.variable (4 : Fin 5)
  exact ⟨ambient l m,constantAbs (.convert hval tyEq tyEq.formations.2)⟩
#print axioms checked
end QHY
