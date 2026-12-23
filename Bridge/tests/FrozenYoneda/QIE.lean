import QIB
/-! A pinned consumer of exactly the open judgmental comparison proved by
the newer YonedaProgram.correct.agrees. This file does not import that newer
source module: the frozen dependency boundary is intentional. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QIE
set_option maxRecDepth 8000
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

theorem changeLeft {k n d : Nat} {Γ : Block k n} {A : TypeAt k n d} {x y z p : Term k n}
    (g : Valid Γ) (e : TermEq Γ y x A) (hz : HasType Γ z A) (hp : HasType Γ p (.identity A x z)) :
    HasType Γ p (.identity A y z) := by
  have t := TypeEq.instantiate g hz.formation (idLeftForm g hz) (.symm e.typings.2 e.typings.1 e)
  rw (config := {transparency := .default}) [idLeftAt,idLeftAt] at t
  exact .convert hp t t.formations.2
private theorem projection (l m : Nat) : OpenMap (YonedaEvaluation.context l m) (QHY.G l m) QHZ.m0 := by
  let h := QHY.ambient l m
  have imgs : ∀ i, HasType (QHY.G l m) (QHZ.m0.variables i) (((YonedaEvaluation.context l m).lookup i).type.subst QHZ.m0) := by
    rintro ⟨(_|_|_|j),hj⟩
    · exact h.variable (0 : Fin 5)
    · exact h.variable (1 : Fin 5)
    · exact h.variable (2 : Fin 5)
    · exact False.elim (by change j+3<3 at hj; omega)
  exact ⟨(by intro _ _ _; rfl),fun i => (imgs i).formation,imgs⟩
abbrev namedApplication (l m : Nat) (E : Term 0 3) : Term 0 5 :=
  .app ((YonedaEvaluation.result l m).subst QHZ.m0) (E.subst QHZ.m0) (QIA.Iu l m)
abbrev namedRHS (l m : Nat) (E : Term 0 3) : TypeAt 0 5 m :=
  .identity (QHY.val l m 0 (QHY.a 0)) (namedApplication l m E) QIA.u
theorem applied (l m : Nat) (E : Term 0 3)
    (e : CheckedTermEq (YonedaEvaluation.context l m) E (YonedaEvaluation.term l m) (YonedaEvaluation.type l m)) :
    TermEq (QHY.G l m) (namedApplication l m E) (QIA.actual l m) (QHY.val l m 0 (QHY.a 0)) :=
  TermEq.applyCongr (QHY.ambient l m) (e.derives.subst (projection l m)) (.refl (QIA.betaU l m).typings.1)
theorem actualNamedHomotopy (l m : Nat) (E : Term 0 3)
    (e : CheckedTermEq (YonedaEvaluation.context l m) E (YonedaEvaluation.term l m) (YonedaEvaluation.type l m)) :
    ∃ t : Term 0 4, CheckedTyping (QHW.ctx l m) t (.pi (.mk (QHW.input l m) (namedRHS l m E))) := by
  obtain ⟨p,hp⟩ := QIA.rightTriangle l m
  let g := QHY.ambient l m
  let hu : HasType (QHY.G l m) QIA.u (QHY.val l m 0 (QHY.a 0)) := g.variable (4 : Fin 5)
  let proof := changeLeft g (applied l m E e) hu hp.derives
  let B := Binder.mk (QHW.input l m) (namedRHS l m E)
  exact ⟨.lam B p,(QHW.checked l m).valid,.lam (.pi (QHW.checked l m).derives.formation.piPremises.1 proof.formation) proof⟩
theorem globalConsumer (l m : Nat) (E : Term 0 3)
    (e : CheckedTermEq (YonedaEvaluation.context l m) E (YonedaEvaluation.term l m) (YonedaEvaluation.type l m)) :
    ∃ t : Term 0 4, CheckedTyping (QIB.G l m) t
       ((Ty.pi (.mk (QHW.input l m) (namedRHS l m E))).subst (QIB.read l m)) := by
  obtain ⟨p,h⟩ := actualNamedHomotopy l m E e
  exact ⟨p.subst (QIB.read l m),(QIB.globalInverse l m).valid,h.derives.subst (QIB.frame l m)⟩
private theorem weakSingle {k n d : Nat} (A : TypeAt k n d) (t : Term k n) :
    (A.subst (QHV.wk k n)).subst (Substitution.single t) = A := by
  have p : (Substitution.single t).comp (QHV.wk k n) = Substitution.identity (root k n) := by
    apply Environment.root_ext
    · exact ShapeTuple.id_comp _
    · intro i; exact Substitution.variables_single_earlier t i
  exact (Ty.subst_comp A (Substitution.single t) (QHV.wk k n)).symm.trans ((congrArg (A.subst ·) p).trans (Ty.subst_id _))
abbrev idB (l m : Nat) := Binder.mk (YonedaEvaluation.type l m) ((YonedaEvaluation.type l m).subst QHW.wk3)
abbrev redex (l m : Nat) : Term 0 3 :=
  .app (idB l m) (.lam (idB l m) (.var (3 : Fin 4))) (YonedaEvaluation.term l m)
theorem redexChecked (l m : Nat) : CheckedTermEq (YonedaEvaluation.context l m) (redex l m)
    (YonedaEvaluation.term l m) (YonedaEvaluation.type l m) := by
  let orig := YonedaEvaluation.checked l m
  let T := YonedaEvaluation.type l m
  let E := YonedaEvaluation.term l m
  have b := (orig.valid.snoc orig.derives.formation).variable (Fin.last 3)
  rw (config := {transparency := .default}) [Block.lookup_last] at b
  have hl : HasType (YonedaEvaluation.context l m) (.lam (idB l m) (.var (3 : Fin 4))) (.pi (idB l m)) :=
    .lam (.pi orig.derives.formation (orig.derives.formation.weakenTerm T)) b
  have eq := TermEq.computeLam hl b orig.valid orig.derives
  have e : (Tm.var (3 : Fin 4) : Term 0 4).subst (Substitution.single E) = E := Substitution.variables_single_bound E
  change TermEq (YonedaEvaluation.context l m) (redex l m) ((Tm.var (3 : Fin 4) : Term 0 4).subst (Substitution.single E)) ((T.subst (QHV.wk 0 3)).subst (Substitution.single E)) at eq
  rw (config := {transparency := .default}) [e,weakSingle] at eq
  exact ⟨orig.valid,eq⟩
/-- Non-identical source tree, same actual checked application witness. -/
theorem nonLiteral (l m : Nat) : redex l m ≠ YonedaEvaluation.term l m := by intro e; cases e
theorem smoke (l m : Nat) : ∃ t : Term 0 4, CheckedTyping (QIB.G l m) t ((Ty.pi (.mk (QHW.input l m) (namedRHS l m (redex l m)))).subst (QIB.read l m)) := globalConsumer l m (redex l m) (redexChecked l m)
#print axioms smoke
#print axioms globalConsumer
end QIE

