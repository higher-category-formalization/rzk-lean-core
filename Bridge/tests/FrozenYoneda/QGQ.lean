import QGP
open CategoryTheory Limits Opposite MorphismProperty SSet
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGQ
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : Nat}
abbrev Face (s : Finset (Fin (n+1))) := stdSimplex.face.{u} (insert 0 s)
def union : List (Finset (Fin (n+1))) → (Δ[n] : SSet.{u}).Subcomplex
  | [] => QGP.base n
  | s :: l => union l ⊔ Face s
theorem le_base (l : List (Finset (Fin (n+1)))) : QGP.base.{u} n ≤ union l := by
  induction l with
  | nil => exact le_rfl
  | cons s l h => exact h.trans le_sup_left
theorem intersection (s : Finset (Fin (n+1))) (l : List (Finset (Fin (n+1)))) :
    union.{u} l ⊓ Face s = union (l.map (· ∩ s)) := by
  induction l with
  | nil =>
    exact inf_eq_left.mpr (QGP.le_face _ (Finset.mem_insert_self ..))
  | cons t l ih =>
    have hd (A B C : (Δ[n] : SSet.{u}).Subcomplex) : (A ⊔ B) ⊓ C = (A ⊓ C) ⊔ (B ⊓ C) := by
      ext d x
      change ((_ ∨ _) ∧ _) ↔ ((_ ∧ _) ∨ (_ ∧ _))
      tauto
    simp only [List.map_cons, union, hd, ih]
    congr 1
    unfold Face; rw [stdSimplex.face_inter_face]
    congr 1; ext z; simp; tauto
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X)
theorem all_unions (hp : IsReedyLeftFibration p) (l : List (Finset (Fin (n+1)))) :
    QGN.Good p (QGP.mark (le_base l)) := by
  suffices H : ∀ m (xs : List (Finset (Fin (n+1)))), xs.length ≤ m →
      QGN.Good p (QGP.mark (le_base xs)) from H l.length l le_rfl
  intro m; induction m with
  | zero =>
    intro xs h
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst xs
    exact QGP.good_iso p (stdSimplex.faceSingletonIso (0 : Fin (n+1))).hom
  | succ m ih =>
    intro xs len
    cases xs with
    | nil => exact QGP.good_iso p (stdSimplex.faceSingletonIso (0 : Fin (n+1))).hom
    | cons s l =>
      have hl : l.length ≤ m := Nat.le_of_succ_le_succ len
      let t := l.map (· ∩ s)
      let I := union.{u} t
      let L := union.{u} l
      let F := Face.{u} s
      let D := union.{u} (s :: l)
      have sq : Subcomplex.BicartSq I L F D := ⟨rfl,intersection s l⟩
      have goodI := ih t (by simpa [t] using hl)
      have goodF := QGP.face p hp (insert 0 s) (Finset.mem_insert_self ..)
      have goodIF : QGN.Good p (Subcomplex.homOfLE sq.le₁₃) :=
        QGL.cancel p (QGP.mark (le_base t)) _ hp.1 goodI goodF
      have goodLD := QGN.push p sq.isPushout goodIF
      exact QGN.comp p (QGP.mark (le_base l)) (Subcomplex.homOfLE sq.le₂₄) (ih l hl) goodLD
#print axioms all_unions
end
end QGQ
