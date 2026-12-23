import QIB
/-! The actual single section datum of the original unexpanded evaluation,
as a C1 dependent pair whose second component types against the first.
It is the has-section component, not the full isEquiv witness. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QID
set_option maxRecDepth 10000
def S (l m : Nat) : TypeAt 0 4 (max m (max l (max l m))) := Ty.pi (QHW.B l m)
def Gs (l m : Nat) : Block 0 5 := (QHW.ctx l m).snoc (S l m)
abbrev input5 (l m : Nat) : TypeAt 0 5 m := YonedaEvaluation.value l m 2 (.var (1 : Fin 5))
def Gsu (l m : Nat) : Block 0 6 := (Gs l m).snoc (input5 l m)
abbrev v6 : Term 0 6 := .var (5 : Fin 6)
abbrev s6 : Term 0 6 := .var (4 : Fin 6)
abbrev a6 (l m : Nat) : TypeAt 0 6 m := YonedaEvaluation.value l m 3 (.var (1 : Fin 6))
abbrev w3 : RawMap 0 3 0 6 := Substitution.prefixInclusion (root 0 6) 3 (by decide)
abbrev w4 : RawMap 0 4 0 6 := Substitution.prefixInclusion (root 0 6) 4 (by decide)
abbrev ss (l m : Nat) : Term 0 6 := .app ((QHW.B l m).subst w4) s6 v6
abbrev ev (l m : Nat) : Term 0 6 :=
  .app ((YonedaEvaluation.result l m).subst w3) ((YonedaEvaluation.term l m).subst w3) (ss l m)
def R (l m : Nat) : TypeAt 0 6 m := Ty.identity (a6 l m) (ev l m) v6
def P (l m : Nat) : TypeAt 0 5 (max m m) := Ty.pi (Binder.mk (input5 l m) (R l m))
def pairTy (l m : Nat) : TypeAt 0 4 (max (max m (max l (max l m))) (max m m)) := Ty.sigma (Binder.mk (S l m) (P l m))
private theorem g (l m : Nat) : Valid (Gs l m) :=
 (QHW.checked l m).valid.snoc (QHW.checked l m).derives.formation
private theorem ca (l m : Nat) : Form (Gs l m) (input5 l m) := by
 let h := g l m
 exact .el ((h.variable (2 : Fin 5)).apply h (h.variable (1 : Fin 5)))
private theorem g6 (l m : Nat) : Valid (Gsu l m) := (g l m).snoc (ca l m)
private theorem evTyped (l m : Nat) : HasType (Gsu l m) ((YonedaEvaluation.term l m).subst w3) ((YonedaEvaluation.type l m).subst w3) := by
 let wA := QHV.wk 0 3
 let wB := QHV.wk 0 4
 let wC := QHV.wk 0 5
 let original := YonedaEvaluation.checked l m
 have h := ((original.derives.weakenTerm (QHW.cov l m)).weakenTerm (S l m)).weakenTerm (input5 l m)
 have p : wC.comp (wB.comp wA) = w3 := by apply Environment.root_ext <;> intros <;> rfl
 have fuseT (b : Term 0 3) : ((b.subst wA).subst wB).subst wC = b.subst w3 := by rw (config := {transparency := .default}) [← Tm.subst_comp,← Tm.subst_comp,Substitution.comp_assoc,p] <;> rfl
 have fuseA {d : Nat} (b : TypeAt 0 3 d) : ((b.subst wA).subst wB).subst wC = b.subst w3 := by rw (config := {transparency := .default}) [← Ty.subst_comp,← Ty.subst_comp,Substitution.comp_assoc,p] <;> rfl
 exact fuseA _ ▸ fuseT _ ▸ h
private theorem applied (l m : Nat) : HasType (Gsu l m) (ss l m) ((Ty.pi (YonedaEvaluation.transform l m 0)).subst w3) := by
 let h := g6 l m
 have s : HasType (Gsu l m) s6 ((S l m).subst w4) := by
   let hh := h.variable (4 : Fin 6)
   change HasType (Gsu l m) s6 ((Gsu l m).toContext.lookup (4 : Fin 6)).type at hh
   rw (config := {transparency := .default}) [Context.lookup_subst_prefix] at hh
   exact hh
 let r : RawMap 0 5 0 6 := (Substitution.single v6).comp w4.bind
 have u6 : HasType (Gsu l m) v6 ((QHW.input l m).subst w4) := h.variable (5 : Fin 6)
 have raw := s.apply h u6
 have proj : r.comp (QIA.W4.comp QHW.wk3) = w3 := by
   apply Environment.root_ext
   · rfl
   · rintro ⟨(_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+3<3 at hj; omega)
 let T := Ty.pi (YonedaEvaluation.transform l m 0)
 have fuse : (((Ty.pi (YonedaEvaluation.transform l m 2)).subst w4.bind).subst (Substitution.single v6)) = T.subst w3 :=
   (Ty.subst_comp _ (Substitution.single v6) w4.bind).symm.trans
     ((congrArg (Ty.subst · r) (QHW.transWk l m).symm).trans
       ((congrArg (Ty.subst · r) (Ty.subst_comp T QIA.W4 QHW.wk3).symm).trans
         ((Ty.subst_comp T r (QIA.W4.comp QHW.wk3)).symm.trans (congrArg (T.subst ·) proj))))
 exact fuse ▸ raw
theorem pairForm (l m : Nat) : Form (QHW.ctx l m) (pairTy l m) := by
 let h := g6 l m
 have hv : HasType (Gsu l m) v6 (a6 l m) := h.variable (5 : Fin 6)
 have ef := (evTyped l m).apply h (applied l m)
 exact .sigma (QHW.checked l m).derives.formation (.pi (ca l m) (.identity hv.formation ef hv))
abbrev put (l m : Nat) : RawMap 0 5 0 4 := Substitution.single (QHW.inverse l m)
private theorem p3 (l m : Nat) : (put l m).bind.comp w3 = QHZ.m0 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+3<3 at hj; omega)
private theorem p4 (l m : Nat) : (put l m).bind.comp w4 = QIA.W4 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+4<4 at hj; omega)
private theorem liftEarlier (z : Term 0 4) : (Substitution.single z).bind.variables (4 : Fin 6) = z.subst QIA.W4 := by
  have h := Substitution.variables_bind_earlier (Substitution.single z) (4 : Fin 5)
  have v := Substitution.variables_single_bound z
  exact h.trans ((congrArg (fun w : Term 0 4 => w.reindex (Rename.weakenTerm (root 0 4))) v).trans (Tm.subst_ofRename z (Rename.weakenTerm (root 0 4))).symm)
private theorem putS (l m : Nat) : (ss l m).subst (put l m).bind = QIA.Iu l m := by
  change Tm.app (((QHW.B l m).subst w4).subst (put l m).bind) ((put l m).bind.variables (4 : Fin 6)) ((put l m).bind.variables (5 : Fin 6)) = _
  rw (config := {transparency := .default}) [← Binder.subst_comp,p4]
  rw (config := {transparency := .default}) [show (put l m).bind.variables (4 : Fin 6) = (QHW.inverse l m).subst QIA.W4 from liftEarlier _]
  rfl
private theorem putEv (l m : Nat) : (ev l m).subst (put l m).bind = QIA.actual l m := by
  change Tm.app (((YonedaEvaluation.result l m).subst w3).subst (put l m).bind)
    (((YonedaEvaluation.term l m).subst w3).subst (put l m).bind) ((ss l m).subst (put l m).bind) = _
  rw (config := {transparency := .default}) [← Binder.subst_comp,← Tm.subst_comp,p3,putS]
  rfl
theorem substituted (l m : Nat) :
    (P l m).subst (put l m) = Ty.pi (.mk (QHW.input l m) (QIA.RHS l m)) := by
  change Ty.pi (Binder.mk ((input5 l m).subst (put l m)) (Ty.identity ((a6 l m).subst (put l m).bind)
     ((ev l m).subst (put l m).bind) (v6.subst (put l m).bind))) = _
  rw (config := {transparency := .default}) [putEv]
  rfl
theorem checked (l m : Nat) : ∃ pair : Term 0 4, CheckedTyping (QHW.ctx l m) pair (pairTy l m) := by
  obtain ⟨p,h⟩ := QIA.checkedHomotopy l m
  have hp : HasType (QHW.ctx l m) p ((P l m).subst (put l m)) := (substituted l m).symm ▸ h.derives
  let B := Binder.mk (S l m) (P l m)
  exact ⟨.pair B (QHW.inverse l m) p, h.valid,.pair (pairForm l m) (QHW.checked l m).derives hp⟩
theorem underFullCovariance (l m : Nat) : ∃ pair : Term 0 4, CheckedTyping (QIB.G l m) pair ((pairTy l m).subst (QIB.read l m)) := by
  obtain ⟨p,h⟩ := checked l m
  exact ⟨p.subst (QIB.read l m),(QIB.globalInverse l m).valid,h.derives.subst (QIB.frame l m)⟩
#print axioms substituted
#print axioms underFullCovariance
end QID

