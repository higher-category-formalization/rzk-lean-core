import QGQ
open CategoryTheory Limits Opposite MorphismProperty SSet
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGR
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : Nat}
theorem union_le (l : List (Finset (Fin (n+1)))) (D : (Δ[n] : SSet.{u}).Subcomplex) :
    QGQ.union l ≤ D ↔ QGP.base n ≤ D ∧ ∀ s ∈ l, QGQ.Face s ≤ D := by
  induction l with
  | nil => simp [QGQ.union]
  | cons s l ih => simp only [QGQ.union,sup_le_iff,ih,List.forall_mem_cons]; tauto
theorem mark_ι {D : (Δ[n] : SSet.{u}).Subcomplex} (h : QGP.base n ≤ D) :
    QGP.mark h ≫ D.ι = horizontalInitialVertex n := by
  apply NatTrans.ext; funext k
  induction k using Opposite.rec with | op k => _
  induction k using SimplexCategory.rec with | _ k => _
  apply ConcreteCategory.hom_ext; intro a
  ext t : 1; rfl
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X)
theorem indexed {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → Finset (Fin (n+1)))
    (hs : ∀ i, 0 ∈ s i) (hp : IsReedyLeftFibration p)
    {D : (Δ[n] : SSet.{u}).Subcomplex} (hD : D = ⨆ i, stdSimplex.face (s i)) :
    ∃ h : QGP.base n ≤ D, QGN.Good p (QGP.mark h) := by
  classical
  let l := Finset.univ.toList.map s
  have mem (i : ι) : s i ∈ l := List.mem_map.mpr ⟨i,by simp,rfl⟩
  have eqF (i : ι) : QGQ.Face.{u} (s i) = stdSimplex.face (s i) := by
    unfold QGQ.Face; rw [Finset.insert_eq_of_mem (hs i)]
  have eq : QGQ.union.{u} l = D := by
    rw [hD]; apply le_antisymm
    · apply (union_le ..).2
      let j : ι := Classical.choice inferInstance
      refine ⟨(QGP.le_face (s j) (hs j)).trans (le_iSup (fun k : ι => stdSimplex.face.{u} (s k)) j),?_⟩
      intro t h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      rw [eqF]; exact le_iSup (fun k : ι => stdSimplex.face.{u} (s k)) a
    · apply iSup_le; intro i; rw [← eqF]
      exact ((union_le l (QGQ.union l)).1 le_rfl).2 _ (mem i)
  rw [← eq]
  exact ⟨QGQ.le_base l,QGQ.all_unions p hp l⟩
theorem zero_horn (hp : IsReedyLeftFibration p) (m : Nat) :
    QGN.Good p (horn (m+1) (0 : Fin (m+2))).ι := by
  let I := ({(0 : Fin (m+2))}ᶜ : Set (Fin (m+2)))
  let : Nonempty I := ⟨⟨(0 : Fin (m+1)).succ, Fin.succ_ne_zero _⟩⟩
  let s : I → Finset (Fin (m+2)) := fun i => {i.val}ᶜ
  have hs (i : I) : 0 ∈ s i := by
    change 0 ∈ ({i.val}ᶜ : Finset (Fin (m+2)))
    simpa using (show i.val ≠ 0 from i.property).symm
  let H := horn (m+1) (0 : Fin (m+2))
  obtain ⟨h,hh⟩ := indexed p s hs hp (D:=H) (horn_eq_iSup ..)
  apply QGL.cancel p (QGP.mark h) H.ι hp.1 hh
  rw [mark_ι]; exact hp.2 _
#print axioms indexed
#print axioms zero_horn
end
end QGR
