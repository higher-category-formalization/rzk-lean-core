import QHX
import QHY
/-! Source right triangle in reduced form: transport selected by actual
covariance along the literal identity at a is propositionally equal to u. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QHZ
set_option maxRecDepth 8000
abbrev m0 : RawMap 0 3 0 5 := Substitution.prefixInclusion (root 0 5) 3 (by decide)
abbrev m1 : RawMap 0 4 0 5 := .root (ShapeTuple.id 0) (Fin.lastCases (QHY.a 0) m0.variables)
abbrev m2 (l : Nat) : RawMap 0 5 0 5 := .root (ShapeTuple.id 0) (Fin.lastCases (QHY.ident l 0) m1.variables)
abbrev m3 (l : Nat) : RawMap 0 6 0 5 := .root (ShapeTuple.id 0) (Fin.lastCases (.var (4 : Fin 5)) (m2 l).variables)
private theorem p01 : (Substitution.single (QHY.a 0)).comp m0.bind = m1 := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+4 < 4 at hj; omega)
private theorem p12 (l : Nat) : (Substitution.single (QHY.ident l 0)).comp m1.bind = m2 l := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+5 < 5 at hj; omega)
private theorem p23 (l : Nat) : (Substitution.single (.var (4 : Fin 5) : Term 0 5)).comp (m2 l).bind = m3 l := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+6 < 6 at hj; omega)
theorem contrSub {k n k' n' u : Nat} (W : TypeAt k n u) (s : RawMap k n k' n') :
    (QHV.contr W).subst s = QHV.contr (W.subst s) := by
  change Ty.sigma (.mk (W.subst s) (.pi (.mk ((W.subst (QHV.wk k n)).subst s.bind)
    ((pathBinder (W.subst (QHV.wk k n)) (.var (Fin.last n))).subst s.bind.bind)))) = _
  rw (config := {transparency := .default}) [pathBinder_subst, ← Ty.subst_comp, Substitution.weakenTerm_square, Ty.subst_comp]
  have v : ((Tm.var (Fin.last n) : Term k (n+1)).subst s.bind) = (.var (Fin.last n') : Term k' (n'+1)) :=
    Substitution.variables_bind_bound s
  rw (config := {transparency := .default}) [v]
  rfl
def h1 (l m : Nat) : Term 0 5 := .app ((QHW.Z l m).subst m0) (.var (3 : Fin 5)) (QHY.a 0)
def h2 (l m : Nat) : Term 0 5 := .app ((QHW.F l m).subst m1) (h1 l m) (QHY.ident l 0)
def c (l m : Nat) : Term 0 5 := .app ((QHW.U l m).subst (m2 l)) (h2 l m) (.var (4 : Fin 5))
abbrev W (l m : Nat) := (QHU.sigma l m).subst (m3 l)
theorem centerHyp (l m : Nat) : HasType (QHY.G l m) (c l m) (QHV.contr (W l m)) := by
  let g := QHY.ambient l m
  have hh := g.variable (3 : Fin 5)
  change HasType (QHY.G l m) (.var (3 : Fin 5)) ((QHY.G l m).toContext.lookup (3 : Fin 5)).type at hh
  rw (config := {transparency := .default}) [Context.lookup_subst_prefix] at hh
  have old : HasType (QHY.G l m) (.var (3 : Fin 5)) (.pi ((QHW.Z l m).subst m0)) := hh
  have h := old.apply g (g.variable (1 : Fin 5))
  have e1 : (((Ty.pi (QHW.F l m)).subst m0.bind).subst (Substitution.single (QHY.a 0))) =
      .pi ((QHW.F l m).subst m1) := (Ty.subst_comp _ _ _).symm.trans (congrArg ((Ty.pi (QHW.F l m)).subst ·) p01)
  have q1 : HasType (QHY.G l m) (h1 l m) (.pi ((QHW.F l m).subst m1)) := e1 ▸ h
  have q := q1.apply g (QHY.baseId (g.variable (1 : Fin 5)))
  have e2 : (((Ty.pi (QHW.U l m)).subst m1.bind).subst (Substitution.single (QHY.ident l 0))) =
      .pi ((QHW.U l m).subst (m2 l)) := (Ty.subst_comp _ _ _).symm.trans (congrArg ((Ty.pi (QHW.U l m)).subst ·) (p12 l))
  have q2 : HasType (QHY.G l m) (h2 l m) (.pi ((QHW.U l m).subst (m2 l))) := e2 ▸ q
  have r := q2.apply g (g.variable (4 : Fin 5))
  have e3 : (((QHV.contr (QHU.sigma l m)).subst (m2 l).bind).subst (Substitution.single (.var (4 : Fin 5) : Term 0 5))) =
      QHV.contr (W l m) := (Ty.subst_comp _ _ _).symm.trans ((congrArg ((QHV.contr (QHU.sigma l m)).subst ·) (p23 l)).trans (contrSub _ _))
  exact e3 ▸ r
abbrev D (l m : Nat) := (QHV.inner l m).subst (m3 l)
def idPair (l m : Nat) : Term 0 5 := .pair (D l m) (.var (4 : Fin 5)) (QHY.liftId l m)
def transportId (l m : Nat) : Term 0 5 := .fst (D l m) (QHX.centerW (W l m) (c l m))
abbrev m4 (l : Nat) : RawMap 0 7 0 5 := .root (ShapeTuple.id 0) (Fin.lastCases (.var (4 : Fin 5)) (m3 l).variables)
private theorem p34 (l : Nat) : (Substitution.single (.var (4 : Fin 5) : Term 0 5)).comp (m3 l).bind = m4 l := by
  apply Environment.root_ext
  · rfl
  · rintro ⟨(_|_|_|_|_|_|_|j),hj⟩ <;> first | rfl | exact False.elim (by change j+7 < 7 at hj; omega)
private theorem liftLabel (l m : Nat) : (((Ty.extension (QHU.label l m)).subst (m3 l).bind).subst
    (Substitution.single (.var (4 : Fin 5) : Term 0 5))) = Ty.extension (QHY.L l m) := by
  rw (config := {transparency := .default}) [← Ty.subst_comp, p34]
  rfl
theorem pair (l m : Nat) : HasType (QHY.G l m) (idPair l m) (W l m) := by
  have form := (centerHyp l m).formation.sigmaPremises.1
  exact .pair form ((QHY.ambient l m).variable (4 : Fin 5)) ((liftLabel l m).symm ▸ (QHY.checked l m).derives)
private theorem changeRight {k n d : Nat} {Γ : Block k n} {A : TypeAt k n d} {a x y e : Term k n}
    (hv : Valid Γ) (ha : HasType Γ a A) (hxy : TermEq Γ x y A) (he : HasType Γ e (.identity A a x)) :
    HasType Γ e (.identity A a y) := by
  have eq := TypeEq.instantiate hv ha.formation (ha.pathBinderForm hv) hxy
  rw (config := {transparency := .default}) [pathBinder_single, pathBinder_single] at eq
  exact .convert he eq eq.formations.2
/-- Exact source direction of id-arr-covariant-transport. Still a path,
not judgmental equality; the nontrivial contraction is the actual h a id u. -/
theorem rightTriangleReduced (l m : Nat) :
    ∃ e : Term 0 5, HasType (QHY.G l m) e (.identity (QHY.val l m 0 (QHY.a 0))
      (transportId l m) (.var (4 : Fin 5))) := by
  let hv := QHY.ambient l m
  have hc := centerHyp l m
  have hu := hv.variable (4 : Fin 5)
  have cand := pair l m
  obtain ⟨e,he⟩ := QHX.uniqueFromCenter hv hc cand
  have beta : TermEq (QHY.G l m) (.fst (D l m) (idPair l m)) (.var (4 : Fin 5)) (QHY.val l m 0 (QHY.a 0)) :=
    .fstBeta cand.projectFirst hu cand
  exact ⟨e,changeRight hv hc.projectFirst.projectFirst beta he⟩
#print axioms rightTriangleReduced
#print axioms centerHyp
#print axioms pair
end QHZ
