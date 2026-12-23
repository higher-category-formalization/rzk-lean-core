import QHZ
/-! The complete *first* Yoneda homotopy on the actual frozen application.
C1 β-reduction traverses the mounted evaluation and all three arguments
of the curried source inverse. This is not the converse triangle. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QIA
def LamUnder {k n} (Γ : Block k n) : Term k n → Prop
  | .lam (.mk A B) b => HasType (Γ.snoc A) b B
  | _ => True
theorem lamInv {k n t : Nat} {Γ : Block k n} {b : Term k n} {T : TypeAt k n t}
    (h : HasType Γ b T) : LamUnder Γ b :=
  match h with
  | .lam _ hb => hb
  | .convert h _ _ => lamInv h
  | .var .. => True.intro
  | .star .. => True.intro
  | .line .. => True.intro
  | .quote .. => True.intro
  | .up .. => True.intro
  | .down .. => True.intro
  | .app .. => True.intro
  | .pair .. => True.intro
  | .fst .. => True.intro
  | .snd .. => True.intro
  | .abs .. => True.intro
  | .eval .. => True.intro
  | .identityRefl .. => True.intro
  | .j .. => True.intro
termination_by structural h

theorem betaAt {k n k' n' d c : Nat} {Γ : Block k' n'} {A : TypeAt k n d} {B : TypeAt k (n+1) c}
    {b : Term k (n+1)} (s : RawMap k n k' n') (t : RawMap k (n+1) k' n')
    {arg : Term k' n'} (h : HasType Γ ((Tm.lam (.mk A B) b).subst s) ((Ty.pi (.mk A B)).subst s))
    (hg : Valid Γ) (ha : HasType Γ arg (A.subst s)) (eq : (Substitution.single arg).comp s.bind = t) :
    TermEq Γ (.app ((Binder.mk A B).subst s) ((Tm.lam (.mk A B) b).subst s) arg)
      (b.subst t) (B.subst t) := by
  have hb : HasType (Γ.snoc (A.subst s)) (b.subst s.bind) (B.subst s.bind) := lamInv h
  have raw := TermEq.computeLam h hb hg ha
  have v := ((Tm.subst_comp b (Substitution.single arg) s.bind).symm.trans (congrArg (b.subst ·) eq))
  have w := ((Ty.subst_comp B (Substitution.single arg) s.bind).symm.trans (congrArg (B.subst ·) eq))
  exact w ▸ v ▸ raw
abbrev W4 : RawMap 0 4 0 5 := QHV.wk 0 4
abbrev Id5 : RawMap 0 5 0 5 := Substitution.identity (root 0 5)
abbrev a5 : RawMap 0 6 0 5 := Substitution.single (QHY.a 0)
abbrev f5 (l : Nat) : RawMap 0 7 0 5 := .root (ShapeTuple.id 0) (Fin.lastCases (QHY.ident l 0) a5.variables)
abbrev u : Term 0 5 := .var (4 : Fin 5)
private theorem uMap : (Substitution.single u).comp W4.bind = Id5 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+5<5 at hj; omega)
private theorem idMap (l : Nat) : (Substitution.single (QHY.ident l 0)).comp a5.bind = f5 l := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+7<7 at hj; omega)
abbrev Iu (l m : Nat) : Term 0 5 := .app ((QHW.B l m).subst W4) ((QHW.inverse l m).subst W4) u
abbrev inner (l m : Nat) : Term 0 6 := .lam (YonedaEvaluation.arrow l m 2) (QHW.body l m)
abbrev outer (l m : Nat) : Term 0 5 := .lam (YonedaEvaluation.transform l m 2) (inner l m)
theorem betaU (l m : Nat) : TermEq (QHY.G l m) (Iu l m) (outer l m) (.pi (YonedaEvaluation.transform l m 2)) := by
  let inv := QHW.checked l m
  let g := QHY.ambient l m
  have e := betaAt (A := QHW.input l m) (B := Ty.pi (YonedaEvaluation.transform l m 2)) (b := outer l m)
    W4 Id5 (inv.derives.weakenTerm (QHW.input l m)) g (g.variable (4 : Fin 5)) uMap
  rw (config := {transparency := .default}) [show Id5 = Substitution.identity (root 0 5) from rfl, Tm.subst_id, Ty.subst_id] at e
  exact e
abbrev Iua (l m : Nat) : Term 0 5 := .app (YonedaEvaluation.transform l m 2) (Iu l m) (QHY.a 0)
abbrev arrowId (l m : Nat) := (YonedaEvaluation.arrow l m 2).subst a5
theorem betaA (l m : Nat) : TermEq (QHY.G l m) (Iua l m) ((inner l m).subst a5) (.pi (arrowId l m)) := by
  let g := QHY.ambient l m
  have ueq := betaU l m
  have ha := g.variable (1 : Fin 5)
  have c := TermEq.applyCongr g ueq (TermEq.refl ha)
  have b := TermEq.computeLam ueq.typings.2 (lamInv ueq.typings.2) g ha
  exact .trans c.typings.1 b.typings.2 c b
abbrev fullThree (l m : Nat) : Term 0 5 := .app (arrowId l m) (Iua l m) (QHY.ident l 0)
theorem betaF (l m : Nat) : TermEq (QHY.G l m) (fullThree l m) ((QHW.body l m).subst (f5 l)) (QHY.val l m 0 (QHY.a 0)) := by
  let g := QHY.ambient l m
  have ae := betaA l m
  have raw := QHY.baseId (l := l) (g.variable (1 : Fin 5))
  let target := ae.typings.1.formation.piPremises.1
  let eid := TypeEq.elQuote target raw.formation
  have fd := HasType.convert raw (.symm raw.formation target eid) target
  have cc := TermEq.applyCongr g ae (.refl fd)
  have be := betaAt (A := YonedaEvaluation.decoded l 3 (.var (5 : Fin 6))) (B := YonedaEvaluation.value l m 4 (.var (5 : Fin 7)))
    (b := QHW.body l m) a5 (f5 l) ae.typings.2 g fd (idMap l)
  exact .trans cc.typings.1 be.typings.2 cc be
private theorem e0 (l : Nat) : (f5 l).comp QHW.map0 = QHZ.m0 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+3<3 at hj; omega)
private theorem e1 (l : Nat) : (f5 l).comp QHW.map1 = QHZ.m1 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+4<4 at hj; omega)
private theorem e2 (l : Nat) : (f5 l).comp QHW.map2 = QHZ.m2 l := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+5<5 at hj; omega)
private theorem e3 (l : Nat) : (f5 l).comp QHW.map3 = QHZ.m3 l := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+6<6 at hj; omega)
private theorem reduce0 (l m : Nat) : (QHW.atx l m).subst (f5 l) = QHZ.h1 l m := by
  change Tm.app (((QHW.Z l m).subst QHW.map0).subst (f5 l)) ((.var (3 : Fin 7) : Term 0 7).subst (f5 l)) ((.var (5 : Fin 7) : Term 0 7).subst (f5 l)) = _
  rw (config := {transparency := .default}) [← Binder.subst_comp, e0]
  rfl
private theorem reduce1 (l m : Nat) : (QHW.atf l m).subst (f5 l) = QHZ.h2 l m := by
  change Tm.app (((QHW.F l m).subst QHW.map1).subst (f5 l)) ((QHW.atx l m).subst (f5 l)) ((.var (6 : Fin 7) : Term 0 7).subst (f5 l)) = _
  rw (config := {transparency := .default}) [← Binder.subst_comp, e1, reduce0]
  rfl
private theorem reduce2 (l m : Nat) : (QHW.atu l m).subst (f5 l) = QHZ.c l m := by
  change Tm.app (((QHW.U l m).subst QHW.map2).subst (f5 l)) ((QHW.atf l m).subst (f5 l)) ((.var (4 : Fin 7) : Term 0 7).subst (f5 l)) = _
  rw (config := {transparency := .default}) [← Binder.subst_comp, e2, reduce1]
  rfl
theorem reduceBody (l m : Nat) : (QHW.body l m).subst (f5 l) = QHZ.transportId l m := by
  change Tm.fst (((QHV.inner l m).subst QHW.map3).subst (f5 l))
    (.fst (((QHV.outer (QHU.sigma l m)).subst QHW.map3).subst (f5 l)) ((QHW.atu l m).subst (f5 l))) = _
  rw (config := {transparency := .default}) [← Binder.subst_comp, ← Binder.subst_comp, e3, reduce2]
  have contract : ((QHV.outer (QHU.sigma l m)).subst (QHZ.m3 l)) = QHV.outer (QHZ.W l m) := by
    have eq := QHZ.contrSub (QHU.sigma l m) (QHZ.m3 l)
    change Ty.sigma ((QHV.outer (QHU.sigma l m)).subst (QHZ.m3 l)) = Ty.sigma (QHV.outer (QHZ.W l m)) at eq
    injection eq with _ _ h

  rw [contract]
  rfl
abbrev assn (l m : Nat) : RawMap 0 4 0 5 :=
  .root (ShapeTuple.id 0) (Fin.lastCases (Iu l m) QHZ.m0.variables)
private theorem evMap (l m : Nat) : (Substitution.single (Iu l m)).comp QHZ.m0.bind = assn l m := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+4<4 at hj; omega)
abbrev actual (l m : Nat) : Term 0 5 :=
  .app ((YonedaEvaluation.result l m).subst QHZ.m0) ((YonedaEvaluation.term l m).subst QHZ.m0) (Iu l m)
private theorem evalTyping (l m : Nat) :
    HasType (QHY.G l m) ((YonedaEvaluation.term l m).subst QHZ.m0) ((YonedaEvaluation.type l m).subst QHZ.m0) := by
  let orig := YonedaEvaluation.checked l m
  have h := (orig.derives.weakenTerm (QHW.cov l m)).weakenTerm (QHW.input l m)
  have w : W4.comp QHW.wk3 = QHZ.m0 := by apply Environment.root_ext <;> intros <;> rfl
  have te := (Tm.subst_comp (YonedaEvaluation.term l m) W4 QHW.wk3).symm.trans (congrArg ((YonedaEvaluation.term l m).subst ·) w)
  have ty := (Ty.subst_comp (YonedaEvaluation.type l m) W4 QHW.wk3).symm.trans (congrArg ((YonedaEvaluation.type l m).subst ·) w)
  exact ty ▸ te ▸ h
private theorem outerBody (l m : Nat) : (YonedaEvaluation.body l m).subst (assn l m) = fullThree l m := by
  rfl
theorem actualReduces (l m : Nat) : TermEq (QHY.G l m) (actual l m) (QHZ.transportId l m) (QHY.val l m 0 (QHY.a 0)) := by
  have ev := betaAt (A := Ty.pi (YonedaEvaluation.transform l m 0)) (B := YonedaEvaluation.value l m 1 (YonedaEvaluation.base 0 2))
    (b := YonedaEvaluation.body l m) QHZ.m0 (assn l m) (evalTyping l m) (QHY.ambient l m)
    (betaU l m).typings.1 (evMap l m)
  rw (config := {transparency := .default}) [outerBody] at ev
  have inside := betaF l m
  rw (config := {transparency := .default}) [reduceBody] at inside
  exact .trans ev.typings.1 inside.typings.2 ev inside
private abbrev idLeft {k n d : Nat} (A : TypeAt k n d) (t : Term k n) : TypeAt k (n+1) d :=
  .identity (A.subst (QHV.wk k n)) (.var (Fin.last n)) (t.subst (QHV.wk k n))
private theorem idLeftAt {k n d : Nat} (A : TypeAt k n d) (t x : Term k n) :
    (idLeft A t).subst (Substitution.single x) = .identity A x t := by
  have proj : (Substitution.single x).comp (QHV.wk k n) = Substitution.identity (root k n) := by
    apply Environment.root_ext
    · exact ShapeTuple.id_comp _
    · intro i; exact Substitution.variables_single_earlier x i
  change Ty.identity ((A.subst _).subst _) ((Substitution.single x).variables (Fin.last n))
    ((t.subst _).subst _) = _
  rw (config := {transparency := .default}) [← Ty.subst_comp, ← Tm.subst_comp,proj,Ty.subst_id,Tm.subst_id,Substitution.variables_single_bound]
private theorem idLeftForm {k n d : Nat} {Γ : Block k n} {A : TypeAt k n d}
    {t : Term k n} (hv : Valid Γ) (ht : HasType Γ t A) : Form (Γ.snoc A) (idLeft A t) := by
  have y := (hv.snoc ht.formation).variable (Fin.last n)
  rw (config := {transparency := .default}) [Block.lookup_last] at y
  exact .identity (ht.formation.weakenTerm A) y (ht.weakenTerm A)
abbrev RHS (l m : Nat) : TypeAt 0 5 m := .identity (QHY.val l m 0 (QHY.a 0)) (actual l m) u
/-- No extensionality axiom, flattening of the hom, or equality reflection:
the path is in the original codomain and now starts at the unreduced
application of the frozen C1 evaluation to the checked source inverse. -/
theorem rightTriangle (l m : Nat) : ∃ path : Term 0 5, CheckedTyping (QHY.G l m) path (RHS l m) := by
  let g := QHY.ambient l m
  have beta := actualReduces l m
  let hu : HasType (QHY.G l m) u (QHY.val l m 0 (QHY.a 0)) := g.variable (4 : Fin 5)
  have eq := TypeEq.instantiate g hu.formation (idLeftForm g hu) (TermEq.symm beta.typings.2 beta.typings.1 beta)
  rw (config := {transparency := .default}) [idLeftAt,idLeftAt] at eq
  obtain ⟨p,hp⟩ := QHZ.rightTriangleReduced l m
  exact ⟨p,g,.convert hp eq eq.formations.2⟩
/-- One single C1 term, abstracted over the input u, of the first homotopy. -/
theorem checkedHomotopy (l m : Nat) : ∃ t : Term 0 4, CheckedTyping (QHW.ctx l m) t (.pi (.mk (QHW.input l m) (RHS l m))) := by
  obtain ⟨p,e⟩ := rightTriangle l m
  let inv := QHW.checked l m
  exact ⟨.lam (.mk (QHW.input l m) (RHS l m)) p,inv.valid,
    .lam (.pi inv.derives.formation.piPremises.1 e.derives.formation) e.derives⟩
#print axioms rightTriangle
#print axioms checkedHomotopy
#print axioms actualReduces
#print axioms reduceBody
#print axioms betaAt
#print axioms betaF
end QIA
