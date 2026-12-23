import QHU
import RzkCore.C1.DependentSum
import RzkCore.C1.Identity
open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify RzkSource.C1
namespace QHV
abbrev wk (k n : Nat) := Substitution.weakenTerm (Guard := Tope) (root k n)
/-- The literal Σ w:W, Π w':W, Id_W(w,w') with all weakenings explicit. -/
def paths {k n u : Nat} (W : TypeAt k n u) : TypeAt k (n+1) (max u u) :=
  let V := W.subst (wk k n)
  .pi (.mk V (pathBinder V (.var (Fin.last n))))
def outer {k n u : Nat} (W : TypeAt k n u) : Binder IntervalExpr Tope (root k n) u (max u u) :=
  .mk W (paths W)
abbrev contr {k n u : Nat} (W : TypeAt k n u) := Ty.sigma (outer W)
theorem contractFormation {k n u : Nat} {Γ : Block k n} {W : TypeAt k n u}
    (h : CheckedForm Γ W) : CheckedForm Γ (contr W) := by
  have w := (h.valid.snoc h.derives).variable (Fin.last n)
  rw (config := { transparency := .default }) [Block.lookup_last] at w
  exact ⟨h.valid,.sigma h.derives (.pi (h.derives.weakenTerm W)
    (w.pathBinderForm (h.valid.snoc h.derives)))⟩
abbrev inner (l m : Nat) : Binder IntervalExpr Tope (root 0 6) m m :=
  .mk (YonedaEvaluation.value l m 3 (.var (3 : Fin 6))) (.extension (QHU.label l m))
abbrev block (l m : Nat) := (QHU.cu l m).snoc (contr (QHU.sigma l m))
abbrev witness : Term 0 7 := .var (Fin.last 6)
def center (l m : Nat) : Term 0 7 :=
  .fst ((outer (QHU.sigma l m)).subst (wk 0 6)) witness
def transport (l m : Nat) : Term 0 7 :=
  .fst ((inner l m).subst (wk 0 6)) (center l m)
abbrev cod (l m : Nat) := YonedaEvaluation.value l m 4 (.var (3 : Fin 7))
/-- This context contains the actual specialized covariance assumption
is-contr(Σ v : C(x), dhom_f(u,v)); it is not an assumed endpoint or an
assumed inverse. The term is precisely the two first projections in the old
Rzk covariant-transport after unfolding center-contraction. -/
theorem checked (l m : Nat) : CheckedTyping (block l m) (transport l m) (cod l m) := by
  let h := contractFormation (QHU.checked l m)
  let hb := h.valid.snoc h.derives
  have c := hb.variable (Fin.last 6)
  rw (config := { transparency := .default }) [Block.lookup_last] at c
  exact ⟨hb,c.projectFirst.projectFirst⟩
/-- The accompanying dependent arrow is the second projection of the center;
its final endpoint is *the term above*, not an unspecified inhabitant. -/
def lifted (l m : Nat) : Term 0 7 := .snd ((inner l m).subst (wk 0 6)) (center l m)
abbrev liftTy (l m : Nat) : TypeAt 0 7 m :=
  ((Ty.extension (QHU.label l m)).subst (wk 0 6).bind).subst (Substitution.single (transport l m))
theorem checked_lift (l m : Nat) : CheckedTyping (block l m) (lifted l m) (liftTy l m) := by
  let h := contractFormation (QHU.checked l m)
  let hb := h.valid.snoc h.derives
  have c := hb.variable (Fin.last 6)
  rw (config := { transparency := .default }) [Block.lookup_last] at c
  exact ⟨hb,c.projectFirst.projectSecond hb⟩
#print axioms contractFormation
#print axioms checked
#print axioms checked_lift
end QHV
