import QIA
/-! Recover the usual unrestricted covariance argument from §8: h is
bound over *both* endpoints. Insert the real partial application h a for
the single fixed-base assumption in QHW/QIA, by a verified open substitution. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QIB
set_option maxRecDepth 8000
abbrev v {n : Nat} (i : Fin n) : Term 0 n := .var i
/-- Source environments A,a,C → A,a,C,x; replace the *old* a by x. -/
abbrev move : RawMap 0 3 0 4 := .root (ShapeTuple.id 0) fun i =>
  if i.val = 1 then v (3 : Fin 4) else v (Fin.ofNat 4 i.val)
abbrev gx (l m : Nat) := (YonedaEvaluation.context l m).snoc (QHW.xB l)
abbrev baseBinder (l m : Nat) := Binder.mk (QHW.xB l) ((QHW.cov l m).subst move)
abbrev fullCov (l m : Nat) := Ty.pi (baseBinder l m)
private theorem mapMove (l m : Nat) : OpenMap (YonedaEvaluation.context l m) (gx l m) move := by
  let orig := (YonedaEvaluation.checked l m).valid
  let g := orig.snoc (show Form (YonedaEvaluation.context l m) (QHW.xB l) from .el (orig.variable (0 : Fin 3)))
  have hh : ∀ i, HasType (gx l m) (move.variables i) (((YonedaEvaluation.context l m).lookup i).type.subst move) := by
    rintro ⟨(_|_|_|j),hj⟩
    · exact g.variable (0 : Fin 4)
    · exact g.variable (3 : Fin 4)
    · exact g.variable (2 : Fin 4)
    · exact False.elim (by change j+3<3 at hj; omega)
  exact ⟨(by intro _ _ _; rfl),fun i => (hh i).formation,hh⟩
theorem fullCovForm (l m : Nat) : Form (YonedaEvaluation.context l m) (fullCov l m) :=
  .pi (.el ((YonedaEvaluation.checked l m).valid.variable (0 : Fin 3))) ((QHW.covForm l m).subst (mapMove l m))
abbrev G (l m : Nat) := (YonedaEvaluation.context l m).snoc (fullCov l m)
abbrev old : RawMap 0 3 0 4 := QHV.wk 0 3
abbrev olda : Term 0 4 := v (1 : Fin 4)
abbrev hAt (l m : Nat) : Term 0 4 := .app ((baseBinder l m).subst old) (v (3 : Fin 4)) olda
abbrev toA : RawMap 0 4 0 4 := (Substitution.single olda).comp old.bind
private theorem recover : toA.comp move = old := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+3<3 at hj; omega)
theorem specialized (l m : Nat) : HasType (G l m) (hAt l m) ((QHW.cov l m).subst old) := by
  let g := (YonedaEvaluation.checked l m).valid.snoc (fullCovForm l m)
  have h := g.variable (Fin.last 3)
  rw (config := {transparency := .default}) [Block.lookup_last] at h
  have h' := h.apply g (g.variable (1 : Fin 4))
  have eq : ((((QHW.cov l m).subst move).subst old.bind).subst (Substitution.single olda)) =
      (QHW.cov l m).subst old :=
    (Ty.subst_comp ((QHW.cov l m).subst move) (Substitution.single olda) old.bind).symm.trans
      ((Ty.subst_comp (QHW.cov l m) toA move).symm.trans (congrArg ((QHW.cov l m).subst ·) recover))
  exact eq ▸ h'
abbrev read (l m : Nat) : RawMap 0 4 0 4 := .root (ShapeTuple.id 0) (Fin.lastCases (hAt l m) old.variables)
theorem frame (l m : Nat) : OpenMap (QHW.ctx l m) (G l m) (read l m) := by
  let g := (YonedaEvaluation.checked l m).valid.snoc (fullCovForm l m)
  have projection : (read l m).comp old = old := by
    apply Environment.root_ext
    · rfl
    · rintro ⟨(_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+3<3 at hj; omega)
  have hh : ∀ i, HasType (G l m) ((read l m).variables i) (((QHW.ctx l m).lookup i).type.subst (read l m)) := by
    rintro ⟨(_|_|_|_|j),hj⟩
    · exact g.variable (0 : Fin 4)
    · exact g.variable (1 : Fin 4)
    · exact g.variable (2 : Fin 4)
    · change HasType (G l m) (hAt l m) (((QHW.ctx l m).lookup (Fin.last 3)).type.subst (read l m))
      rw (config := {transparency := .default}) [Block.lookup_last]
      change HasType (G l m) (hAt l m) (((QHW.cov l m).subst old).subst (read l m))
      have eq := (Ty.subst_comp (QHW.cov l m) (read l m) old).symm.trans (congrArg ((QHW.cov l m).subst ·) projection)
      exact eq.symm ▸ specialized l m
    · exact False.elim (by change j+4<4 at hj; omega)
  exact ⟨(by intro _ _ _; rfl),fun i => (hh i).formation,hh⟩
theorem globalInverse (l m : Nat) : CheckedTyping (G l m) ((QHW.inverse l m).subst (read l m)) ((Ty.pi (QHW.B l m)).subst (read l m)) :=
  ⟨(YonedaEvaluation.checked l m).valid.snoc (fullCovForm l m),(QHW.checked l m).derives.subst (frame l m)⟩
theorem globalRightTriangle (l m : Nat) : ∃ term : Term 0 4, CheckedTyping (G l m) term
    ((Ty.pi (.mk (QHW.input l m) (QIA.RHS l m))).subst (read l m)) := by
  obtain ⟨t,h⟩ := QIA.checkedHomotopy l m
  exact ⟨t.subst (read l m),(globalInverse l m).valid,h.derives.subst (frame l m)⟩
#print axioms fullCovForm
#print axioms specialized
#print axioms globalRightTriangle
end QIB
