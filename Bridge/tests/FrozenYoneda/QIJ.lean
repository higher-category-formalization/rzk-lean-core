import QIE
/-! Three C1 β steps at *arbitrary* u,x,f, before any identification of
u with evid φ. The result is the exact two projections of h x f u. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QIJ
abbrev p4 : RawMap 0 4 0 7 := Substitution.prefixInclusion (root 0 7) 4 (by decide)
abbrev p5 : RawMap 0 5 0 7 := Substitution.prefixInclusion (root 0 7) 5 (by decide)
abbrev p6 : RawMap 0 6 0 7 := Substitution.prefixInclusion (root 0 7) 6 (by decide)
abbrev p7 : RawMap 0 7 0 7 := Substitution.identity (root 0 7)
abbrev u : Term 0 7 := .var (4 : Fin 7)
abbrev x : Term 0 7 := .var (5 : Fin 7)
abbrev f : Term 0 7 := .var (6 : Fin 7)
abbrev one (l m : Nat) : Term 0 7 := .app ((QHW.B l m).subst p4) ((QHW.inverse l m).subst p4) u
abbrev two (l m : Nat) : Term 0 7 := .app ((YonedaEvaluation.transform l m 2).subst p5) (one l m) x
abbrev three (l m : Nat) : Term 0 7 := .app ((YonedaEvaluation.arrow l m 2).subst p6) (two l m) f
theorem ambient (l m : Nat) : Valid (QHW.G l m) := by
  let e := QHW.checked l m
  let pp := e.derives.formation.piPremises
  exact ((e.valid.snoc pp.1).snoc pp.2.piPremises.1).snoc pp.2.piPremises.2.piPremises.1
private theorem proj (l m : Nat) : OpenMap (QHW.ctx l m) (QHW.G l m) p4 := by
  let g := ambient l m
  have hh : ∀ i, HasType (QHW.G l m) (p4.variables i) (((QHW.ctx l m).lookup i).type.subst p4) := by
    rintro ⟨(_|_|_|_|j),hj⟩
    · exact g.variable (0 : Fin 7)
    · exact g.variable (1 : Fin 7)
    · exact g.variable (2 : Fin 7)
    · have h := g.variable (3 : Fin 7)
      change HasType (QHW.G l m) (.var (3 : Fin 7)) ((QHW.G l m).toContext.lookup (3 : Fin 7)).type at h
      rw (config := {transparency := .default}) [Context.lookup_subst_prefix] at h
      change HasType (QHW.G l m) (.var (3 : Fin 7)) (((QHW.ctx l m).lookup (Fin.last 3)).type.subst p4)
      rw (config := {transparency := .default}) [Block.lookup_last,← Ty.subst_comp]
      have eq : p4.comp QHW.wk3 = QHW.map0 := by apply Environment.root_ext <;> intros <;> rfl
      rw [eq]; exact h
    · exact False.elim (by change j+4<4 at hj; omega)
  exact ⟨(by intro _ _ _; rfl),fun i => (hh i).formation,hh⟩
private theorem p45 : (Substitution.single u).comp p4.bind = p5 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+5<5 at hj; omega)
private theorem p56 : (Substitution.single x).comp p5.bind = p6 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+6<6 at hj; omega)
private theorem p67 : (Substitution.single f).comp p6.bind = p7 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+7<7 at hj; omega)
theorem betaU (l m : Nat) : TermEq (QHW.G l m) (one l m) ((QIA.outer l m).subst p5) ((Ty.pi (YonedaEvaluation.transform l m 2)).subst p5) := by
  exact QIA.betaAt (A := QHW.input l m) (B := Ty.pi (YonedaEvaluation.transform l m 2)) (b := QIA.outer l m) p4 p5
    ((QHW.checked l m).derives.subst (proj l m)) (ambient l m) ((ambient l m).variable (4 : Fin 7)) p45
theorem betaX (l m : Nat) : TermEq (QHW.G l m) (two l m) ((QIA.inner l m).subst p6) ((Ty.pi (YonedaEvaluation.arrow l m 2)).subst p6) := by
  let g := ambient l m
  have e := betaU l m
  let hx := g.variable (5 : Fin 7)
  let a := TermEq.applyCongr g e (TermEq.refl hx)
  let b := QIA.betaAt (A := YonedaEvaluation.obj l 0 4) (B := Ty.pi (YonedaEvaluation.arrow l m 2))
    (b := QIA.inner l m) p5 p6 e.typings.2 g hx p56
  have eq := Ty.subst_comp (Ty.pi (YonedaEvaluation.arrow l m 2)) (Substitution.single x) p5.bind
  rw (config := {transparency := .default}) [p56] at eq
  exact .trans (eq.symm ▸ a.typings.1) b.typings.2 (eq.symm ▸ a) b
theorem betaF (l m : Nat) : TermEq (QHW.G l m) (three l m) (QHW.body l m)
    (YonedaEvaluation.value l m 4 (.var (5 : Fin 7))) := by
  let g := ambient l m
  have e := betaX l m
  let hf := g.variable (6 : Fin 7)
  let a := TermEq.applyCongr g e (TermEq.refl hf)
  let C := YonedaEvaluation.value l m 4 (.var (5 : Fin 7))
  let b := QIA.betaAt (A := YonedaEvaluation.decoded l 3 (.var (5 : Fin 6))) (B := C)
    (b := QHW.body l m) p6 p7 e.typings.2 g hf p67
  have eq : (C.subst p6.bind).subst (Substitution.single f) = C := (Ty.subst_comp C _ _).symm.trans ((congrArg (C.subst ·) p67).trans (Ty.subst_id C))
  have d : TermEq (QHW.G l m) (three l m) ((QHW.body l m).subst p7) (C.subst p7) := by
    exact .trans ((Ty.subst_id C).symm ▸ eq ▸ a.typings.1) b.typings.2 ((Ty.subst_id C).symm ▸ eq ▸ a) b
  simpa only [p7,Tm.subst_id,Ty.subst_id] using d
#print axioms betaF
end QIJ

