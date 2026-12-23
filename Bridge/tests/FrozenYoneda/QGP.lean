import QGO
open CategoryTheory Limits Opposite MorphismProperty SSet
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGP
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X)
theorem good_iso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] : QGN.Good p f := by
  intro U V r _
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p f r).2
  infer_instance
abbrev base (n : Nat) := stdSimplex.face.{u} {(0 : Fin (n+1))}
abbrev mark {n : Nat} {A : (Δ[n] : SSet.{u}).Subcomplex} (h : base n ≤ A) :
    (Δ[0] : SSet.{u}) ⟶ A := (stdSimplex.faceSingletonIso 0).hom ≫ Subcomplex.homOfLE h
theorem le_face {n : Nat} (s : Finset (Fin (n+1))) (h : 0 ∈ s) : base.{u} n ≤ stdSimplex.face s :=
  (stdSimplex.face_le_face_iff _ _).2 (Finset.singleton_subset_iff.2 h)
theorem face (hp : IsReedyLeftFibration p) {n : Nat} (s : Finset (Fin (n+1))) (h : 0 ∈ s) :
    QGN.Good p (mark (le_face s h)) := by
  let m := s.card-1
  have hc : s.card = m+1 := by have := Finset.card_pos.mpr ⟨0,h⟩; dsimp [m]; omega
  let e := s.orderIsoOfFin hc
  let d := stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy.{u} s m e)
  have e0 : (e 0).val = 0 := by
    have le := e.monotone (Fin.zero_le (e.symm ⟨0,h⟩))
    rw [e.apply_symm_apply] at le
    exact le_antisymm le (Fin.zero_le _)
  have fac : mark (le_face s h) = horizontalInitialVertex m ≫ d.hom := by
    apply NatTrans.ext; funext k
    induction k using Opposite.rec with | op k => _
    induction k using SimplexCategory.rec with | _ k => _
    apply ConcreteCategory.hom_ext; intro a
    apply Subtype.ext
    ext t : 1
    exact e0.symm
  rw [fac]
  exact QGN.comp p _ _ (hp.2 m) (good_iso p d.hom)
#print axioms face
end
end QGP
