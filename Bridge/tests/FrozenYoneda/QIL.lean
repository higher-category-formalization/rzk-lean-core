import QIK
/-! Feed the old strict pointwise comparison at φ,x,f by the literal
evid φ, and set the other endpoint to the actual unreduced φ x f.
The sole remaining source input is a moving dependent arrow with those
endpoints; no endpoint path or inverse law is hypothesized. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QIL
abbrev phiTy (l m : Nat) := Ty.pi (YonedaEvaluation.transform l m 1)
abbrev Gp (l m : Nat) := (QHW.ctx l m).snoc (phiTy l m)
abbrev Gx (l m : Nat) := (Gp l m).snoc (YonedaEvaluation.obj l 0 4)
abbrev G (l m : Nat) := (Gx l m).snoc (YonedaEvaluation.decoded l 3 (.var (5 : Fin 6)))
abbrev phi : Term 0 7 := .var (4 : Fin 7)
abbrev ev (l m : Nat) : Term 0 7 := .app ((YonedaEvaluation.result l m).subst QHW.map0)
  ((YonedaEvaluation.term l m).subst QHW.map0) phi
abbrev read (l m : Nat) : RawMap 0 7 0 7 := .root (ShapeTuple.id 0) fun i =>
  if i.val = 4 then ev l m else .var i
theorem ambient (l m : Nat) : Valid (G l m) := by
  let orig := YonedaEvaluation.checked l m
  let cf := QHW.covForm l m
  let g4 := orig.valid.snoc cf
  have ph : Form (QHW.ctx l m) (phiTy l m) := orig.derives.formation.piPremises.1.weakenTerm (QHW.cov l m)
  let g5 := g4.snoc ph
  have hx : Form (Gp l m) (YonedaEvaluation.obj l 0 4) := .el (g5.variable (0 : Fin 5))
  let g6 := g5.snoc hx
  have bb := (ph.weakenTerm (phiTy l m)).piPremises.2.piPremises.1
  exact g6.snoc bb
private theorem baseMap (l m : Nat) : OpenMap (YonedaEvaluation.context l m) (G l m) QHW.map0 := by
  let g := ambient l m
  have hh : ∀ i, HasType (G l m) (QHW.map0.variables i) (((YonedaEvaluation.context l m).lookup i).type.subst QHW.map0) := by
    rintro ⟨(_|_|_|j),hj⟩
    · exact g.variable (0 : Fin 7)
    · exact g.variable (1 : Fin 7)
    · exact g.variable (2 : Fin 7)
    · exact False.elim (by change j+3<3 at hj; omega)
  exact ⟨(by intro _ _ _; rfl),fun i => (hh i).formation,hh⟩
theorem phiTyped (l m : Nat) : HasType (G l m) phi ((Ty.pi (YonedaEvaluation.transform l m 0)).subst QHW.map0) := by
  let g := ambient l m
  have hp := g.variable (4 : Fin 7)
  change HasType (G l m) phi ((G l m).toContext.lookup (4 : Fin 7)).type at hp
  rw (config := {transparency := .default}) [Context.lookup_subst_prefix] at hp
  change HasType (G l m) phi ((phiTy l m).subst QIJ.p4) at hp
  let T := Ty.pi (YonedaEvaluation.transform l m 0)
  have d : phiTy l m = T.subst QHW.wk3 := by rfl
  have p : QIJ.p4.comp QHW.wk3 = QHW.map0 := by apply Environment.root_ext <;> intros <;> rfl
  have q : (phiTy l m).subst QIJ.p4 = T.subst QHW.map0 :=
    (congrArg (Ty.subst · QIJ.p4) d).trans ((Ty.subst_comp T QIJ.p4 QHW.wk3).symm.trans (congrArg (T.subst ·) p))
  exact q ▸ hp
theorem evTyped (l m : Nat) : HasType (G l m) (ev l m) (YonedaEvaluation.value l m 4 (.var (1 : Fin 7))) := by
  let g := ambient l m
  exact ((YonedaEvaluation.checked l m).derives.subst (baseMap l m)).apply g (phiTyped l m)
theorem frame (l m : Nat) : OpenMap (QHW.G l m) (G l m) (read l m) := by
  let g := ambient l m
  have hh : ∀ i, HasType (G l m) ((read l m).variables i) (((QHW.G l m).lookup i).type.subst (read l m)) := by
    rintro ⟨(_|_|_|_|_|_|_|j),hj⟩
    · exact g.variable (0 : Fin 7)
    · exact g.variable (1 : Fin 7)
    · exact g.variable (2 : Fin 7)
    · have hp := g.variable (3 : Fin 7)
      change HasType (G l m) (.var (3 : Fin 7)) ((G l m).toContext.lookup (3 : Fin 7)).type at hp
      rw (config := {transparency := .default}) [Context.lookup_subst_prefix] at hp
      change HasType (G l m) (.var (3 : Fin 7)) (((QHW.G l m).toContext.lookup (3 : Fin 7)).type.subst (read l m))
      rw (config := {transparency := .default}) [Context.lookup_subst_prefix]
      have p : (read l m).comp QHW.map0 = QHW.map0 := by
        apply Environment.root_ext
        · rfl
        · rintro ⟨(_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+3<3 at hj; omega)
      change HasType (G l m) (.var (3 : Fin 7)) (((QHW.cov l m).subst QHW.map0).subst (read l m))
      rw (config := {transparency := .default}) [← Ty.subst_comp,p]
      exact hp
    · exact evTyped l m
    · exact g.variable (5 : Fin 7)
    · exact g.variable (6 : Fin 7)
    · exact False.elim (by change j+7<7 at hj; omega)
  exact ⟨(by intro _ _ _; rfl),fun i => (hh i).formation,hh⟩
abbrev atX (l m : Nat) : Term 0 7 := .app ((YonedaEvaluation.transform l m 0).subst QHW.map0) phi QIJ.x
abbrev atF (l m : Nat) : Term 0 7 := .app ((YonedaEvaluation.arrow l m 0).subst QHW.map1) (atX l m) QIJ.f
private theorem map01 : (Substitution.single QIJ.x).comp QHW.map0.bind = QHW.map1 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+4<4 at hj; omega)
private theorem map12 : (Substitution.single QIJ.f).comp QHW.map1.bind = QHW.map2 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+5<5 at hj; omega)
theorem xfTyped (l m : Nat) : HasType (G l m) (atF l m) ((QIK.Y l m).subst (read l m)) := by
  let g := ambient l m
  let p := (phiTyped l m).apply g (g.variable (5 : Fin 7))
  have peq : (((Ty.pi (YonedaEvaluation.arrow l m 0)).subst QHW.map0.bind).subst (Substitution.single QIJ.x)) =
      .pi ((YonedaEvaluation.arrow l m 0).subst QHW.map1) :=
    (Ty.subst_comp _ _ _).symm.trans (congrArg ((Ty.pi (YonedaEvaluation.arrow l m 0)).subst ·) map01)
  have px : HasType (G l m) (atX l m) (.pi ((YonedaEvaluation.arrow l m 0).subst QHW.map1)) := peq ▸ p
  let q := px.apply g (g.variable (6 : Fin 7))
  let R := YonedaEvaluation.value l m 2 (.var (3 : Fin 5))
  have eq : (R.subst QHW.map1.bind).subst (Substitution.single QIJ.f) = R.subst QHW.map2 :=
    (Ty.subst_comp R _ _).symm.trans (congrArg (R.subst ·) map12)
  exact eq ▸ q
abbrev liftTy (l m : Nat) :=
  (((QIK.D l m).subst (read l m).bind).subst (Substitution.single (atF l m)))
abbrev lhs (l m : Nat) := (QIJ.three l m).subst (read l m)
abbrev writtenLeft (l m : Nat) : Term 0 7 :=
  .app (((YonedaEvaluation.arrow l m 2).subst QIJ.p6).subst (read l m))
    (.app (((YonedaEvaluation.transform l m 2).subst QIJ.p5).subst (read l m))
      (.app ((QHW.B l m).subst QIJ.p4) ((QHW.inverse l m).subst QIJ.p4) (ev l m)) QIJ.x) QIJ.f
private theorem fixedCovPrefix (l m : Nat) : (read l m).comp QIJ.p4 = QIJ.p4 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+4<4 at hj; omega)
theorem identifiesLeft (l m : Nat) : lhs l m = writtenLeft l m := by
  change (Tm.app _ (.app _ (.app _ (((QHW.inverse l m).subst QIJ.p4).subst (read l m)) (ev l m)) QIJ.x) QIJ.f) = _
  have t := (Tm.subst_comp (QHW.inverse l m) (read l m) QIJ.p4).symm.trans
    (congrArg ((QHW.inverse l m).subst ·) (fixedCovPrefix l m))
  have b := (Binder.subst_comp (QHW.B l m) (read l m) QIJ.p4).symm.trans
    (congrArg ((QHW.B l m).subst ·) (fixedCovPrefix l m))
  change (Tm.app _ (.app _ (.app (((QHW.B l m).subst QIJ.p4).subst (read l m)) _ _) _) _) = _
  rw [t,b]
  rfl
theorem pointwise (l m : Nat) {d : Term 0 7} (hd : HasType (G l m) d (liftTy l m)) :
    ∃ p : Term 0 7, CheckedTyping (G l m) p
        (.identity ((QIK.Y l m).subst (read l m)) (writtenLeft l m) (atF l m)) := by
  obtain ⟨e,he⟩ := QIK.endpointAt l m (read l m) (ambient l m) (frame l m) (xfTyped l m) hd
  exact ⟨e,ambient l m,(identifiesLeft l m) ▸ he⟩
#print axioms pointwise
end QIL

