import QHV
/-! Fixed-base source inverse: the covariance hypothesis supplies contractions
of all outgoing lift spaces, not the inverse itself. The target is exactly the
frozen transform (including its quoted-and-decoded hom binder). -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QHW
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
abbrev xB (l : Nat) := YonedaEvaluation.obj l 0 2
abbrev fB (l : Nat) := Ty.extension (YonedaEvaluation.hom l 1 (.var (3 : Fin 4)))
abbrev uB (l m : Nat) := YonedaEvaluation.value l m 2 (.var (1 : Fin 5))
abbrev U (l m : Nat) := Binder.mk (uB l m) (QHV.contr (QHU.sigma l m))
abbrev F (l m : Nat) := Binder.mk (fB l) (.pi (U l m))
abbrev Z (l m : Nat) := Binder.mk (xB l) (.pi (F l m))
abbrev cov (l m : Nat) := Ty.pi (Z l m)
theorem hGood (l m : Nat) : ((YonedaEvaluation.homForm l m).replay).isSome = true := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))
theorem covForm (l m : Nat) : Form (YonedaEvaluation.context l m) (cov l m) := by
  let h := QHV.contractFormation (QHU.checked l m)
  let original := YonedaEvaluation.checked l m
  have hx : Form (YonedaEvaluation.context l m) (xB l) := .el (original.valid.variable (0 : Fin 3))
  have hf : Form (QHU.cx l m) (fB l) := (((YonedaEvaluation.homForm l m).replay.get (hGood l m)).down).1
  let g := (original.valid.snoc hx).snoc hf
  have hu : Form (QHU.cf l m) (uB l m) := .el ((g.variable (2 : Fin 5)).apply g (g.variable (1 : Fin 5)))
  exact .pi hx (.pi hf (.pi hu h.derives))
abbrev ctx (l m : Nat) := (YonedaEvaluation.context l m).snoc (cov l m)
abbrev input (l m : Nat) := YonedaEvaluation.value l m 1 (.var (1 : Fin 4))
abbrev B (l m : Nat) := Binder.mk (input l m) (.pi (YonedaEvaluation.transform l m 2))
abbrev map0 : RawMap 0 3 0 7 := Substitution.prefixInclusion (root 0 7) 3 (by decide)
abbrev map1 : RawMap 0 4 0 7 := .root (ShapeTuple.id 0) fun i =>
  .var (Fin.ofNat 7 (if i.val = 3 then 5 else i.val))
abbrev map2 : RawMap 0 5 0 7 := .root (ShapeTuple.id 0) fun i =>
  .var (Fin.ofNat 7 (if i.val = 3 then 5 else if i.val = 4 then 6 else i.val))
abbrev map3 : RawMap 0 6 0 7 := .root (ShapeTuple.id 0) fun i =>
  .var (Fin.ofNat 7 (if i.val = 3 then 5 else if i.val = 4 then 6 else if i.val = 5 then 4 else i.val))
private theorem map01 : (Substitution.single (.var (5 : Fin 7) : Term 0 7) : RawMap 0 8 0 7).comp map0.bind = map1 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+4 < 4 at hj; omega)
private theorem map12 : (Substitution.single (.var (6 : Fin 7) : Term 0 7) : RawMap 0 8 0 7).comp map1.bind = map2 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+5 < 5 at hj; omega)
private theorem map23 : (Substitution.single (.var (4 : Fin 7) : Term 0 7) : RawMap 0 8 0 7).comp map2.bind = map3 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+6 < 6 at hj; omega)
abbrev G (l m : Nat) : Block 0 7 := ((((ctx l m).snoc (input l m)).snoc (YonedaEvaluation.obj l 0 4))).snoc (YonedaEvaluation.decoded l 3 (.var (5 : Fin 6)))
def atx (l m : Nat) : Term 0 7 := .app ((Z l m).subst map0) (.var (3 : Fin 7)) (.var (5 : Fin 7))
def atf (l m : Nat) : Term 0 7 := .app ((F l m).subst map1) (atx l m) (.var (6 : Fin 7))
def atu (l m : Nat) : Term 0 7 := .app ((U l m).subst map2) (atf l m) (.var (4 : Fin 7))
def body (l m : Nat) : Term 0 7 := .fst ((QHV.inner l m).subst map3)
  (.fst ((QHV.outer (QHU.sigma l m)).subst map3) (atu l m))
def inverse (l m : Nat) : Term 0 4 := .lam (B l m) (.lam (YonedaEvaluation.transform l m 2)
  (.lam (YonedaEvaluation.arrow l m 2) (body l m)))
abbrev wk3 : RawMap 0 3 0 4 := QHV.wk 0 3
abbrev wk4 : RawMap 0 4 0 5 := QHV.wk 0 4
abbrev old : RawMap 0 3 0 5 := .root (ShapeTuple.id 0) fun i => .var (⟨i.val, by omega⟩ : Fin 5)
theorem transWk (l m : Nat) : ((Ty.pi (YonedaEvaluation.transform l m 0)).subst wk3).subst wk4 = Ty.pi (YonedaEvaluation.transform l m 2) := by
  rw [← Ty.subst_comp]
  have w : wk4.comp wk3 = old := by apply Environment.root_ext <;> intros <;> rfl
  rw [w]
  rfl
theorem checked (l m : Nat) : CheckedTyping (ctx l m) (inverse l m) (.pi (B l m)) := by
  let original := YonedaEvaluation.checked l m
  let h := original.valid.snoc (covForm l m)
  have ca : Form (ctx l m) (input l m) := .el ((h.variable (2 : Fin 4)).apply h (h.variable (1 : Fin 4)))
  have trans : Form ((ctx l m).snoc (input l m)) (.pi (YonedaEvaluation.transform l m 2)) :=
    (transWk l m) ▸ ((original.derives.formation.piPremises.1.weakenTerm (cov l m)).weakenTerm (input l m))
  let g := ((h.snoc ca).snoc trans.piPremises.1).snoc trans.piPremises.2.piPremises.1
  have hh := g.variable (3 : Fin 7)
  change HasType (G l m) (.var (3 : Fin 7)) ((G l m).toContext.lookup (3 : Fin 7)).type at hh
  rw (config := {transparency := .default}) [Context.lookup_subst_prefix] at hh
  have hcov : HasType (G l m) (.var (3 : Fin 7)) (.pi ((Z l m).subst map0)) := hh
  have hp := hcov.apply g (g.variable (5 : Fin 7))
  have peq : (((Ty.pi (F l m)).subst map0.bind).subst (Substitution.single (.var (5 : Fin 7) : Term 0 7))) =
      .pi ((F l m).subst map1) := (Ty.subst_comp _ _ _).symm.trans (congrArg ((Ty.pi (F l m)).subst ·) map01)
  have p : HasType (G l m) (atx l m) (.pi ((F l m).subst map1)) := peq ▸ hp
  let raw := p.formation.piPremises.1
  let f := g.variable (6 : Fin 7)
  have hq := p.apply g (.convert f (.elQuote f.formation raw) raw)
  have qeq : (((Ty.pi (U l m)).subst map1.bind).subst (Substitution.single (.var (6 : Fin 7) : Term 0 7))) =
      .pi ((U l m).subst map2) := (Ty.subst_comp _ _ _).symm.trans (congrArg ((Ty.pi (U l m)).subst ·) map12)
  have q : HasType (G l m) (atf l m) (.pi ((U l m).subst map2)) := qeq ▸ hq
  have hr := q.apply g (g.variable (4 : Fin 7))
  have req : (((QHV.contr (QHU.sigma l m)).subst map2.bind).subst (Substitution.single (.var (4 : Fin 7) : Term 0 7))) =
      (QHV.contr (QHU.sigma l m)).subst map3 :=
    (Ty.subst_comp _ _ _).symm.trans (congrArg ((QHV.contr (QHU.sigma l m)).subst ·) map23)
  have r : HasType (G l m) (atu l m) ((QHV.contr (QHU.sigma l m)).subst map3) := req ▸ hr
  exact ⟨h,.lam (.pi ca trans) (.lam trans (.lam trans.piPremises.2 r.projectFirst.projectFirst))⟩
#print axioms checked
end QHW
