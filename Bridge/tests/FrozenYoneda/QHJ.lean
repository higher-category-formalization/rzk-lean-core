import QHI
open CategoryTheory Opposite
open scoped Simplicial
namespace QHJ
variable {n : ℕ}
abbrev I (n : ℕ) := Fin (n+1)
private def lower (s : Finset (I n)) (i : I n) := s.filter (· ≤ i)
def floorVal (s : Finset (I n)) (hs : s.Nonempty) (i : I n) : I n :=
  if h : (lower s i).Nonempty then (lower s i).max' h else s.min' hs
theorem floor_mem (s : Finset (I n)) (hs : s.Nonempty) (i : I n) : floorVal s hs i ∈ s := by
  unfold floorVal; split
  next h => exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  next => exact Finset.min'_mem _ _
theorem floor_fix (s : Finset (I n)) (hs : s.Nonempty) {i : I n} (hi : i ∈ s) : floorVal s hs i = i := by
  have hmem : i ∈ lower s i := Finset.mem_filter.mpr ⟨hi,le_rfl⟩
  rw [floorVal,dite_eq_left ⟨i,hmem⟩]
  exact le_antisymm (Finset.mem_filter.mp (Finset.max'_mem (lower s i) ⟨i,hmem⟩)).2 (Finset.le_max' _ _ hmem)
theorem floor_mono (s : Finset (I n)) (hs : s.Nonempty) : Monotone (floorVal s hs) := by
  intro i j hij
  by_cases h : (lower s i).Nonempty
  · obtain ⟨a,ha⟩ := h
    have hinc : lower s i ⊆ lower s j := fun z hz =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans hij⟩
    rw [floorVal,dite_eq_left ⟨a,ha⟩,floorVal,dite_eq_left ⟨a,hinc ha⟩]
    exact Finset.le_max' _ _ (hinc (Finset.max'_mem _ _))
  · rw [floorVal,dite_eq_right h]
    exact Finset.min'_le _ _ (floor_mem _ _ _)
def retract (s : Finset (I n)) (hs : s.Nonempty) : I n →o I n := ⟨floorVal s hs,floor_mono s hs⟩
def admits (k : I n) (s : Finset (I n)) := ∃ j : I n, j ≠ k ∧ j ∉ s
def test (k : I n) (s : Finset (I n)) (hs : s.Nonempty) (h : admits k s) : (Λ[n,k] : SSet.{0}) _⦋n⦌ :=
  ⟨SSet.stdSimplex.objMk (retract s hs),by
    apply (SSet.mem_horn_iff_notMem_range _ k).2
    obtain ⟨j,hj1,hj2⟩ := h
    refine ⟨j,hj1,?_⟩
    rintro ⟨i,rfl⟩
    exact hj2 (floor_mem s hs i)⟩
theorem recover {k : I n} (g : (Λ[n,k] : SSet.{0}) ⟶ QHI.code)
    (s : Finset (I n)) (hs : s.Nonempty) (h : admits k s)
    {d : ℕ} (x : (Λ[n,k] : SSet.{0}) _⦋d⦌) (hx : ∀ i : I d, x.val i ∈ s) :
    g.app _ x = QHI.reindex (SSet.stdSimplex.asOrderHom x.val) (g.app _ (test k s hs h)) := by
  let θ := (SSet.stdSimplex.objEquiv x.val).op
  have hmap : (Λ[n,k] : SSet.{0}).map θ (test k s hs h) = x := by
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact floor_fix s hs (hx i)
  have e := NatTrans.naturality_apply g θ (test k s hs h)
  rw [hmap] at e
  exact e
end QHJ
