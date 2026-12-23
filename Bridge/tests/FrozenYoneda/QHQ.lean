import QHN
open CategoryTheory Opposite
open scoped Simplicial
namespace QHQ
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- On a *based triangle with its entire boundary fixed*, equality on every
vertex and edge holds automatically; it cannot certify the relative homotopy
class of the triangle. More generally the two maps agree on all simplices
whose image misses at least one of the three vertices. -/
theorem agree_on_boundary {Y : SSet.{0}} {w : Y _⦋0⦌} (f g : QHN.R w)
    {n : SimplexCategoryᵒᵖ} (z : (Δ[2] : SSet.{0}).obj n)
    (h : z ∈ (SSet.boundary 2).obj n) :
    f.map.app n z = g.map.app n z := by
  let zz : (∂Δ[2] : SSet.{0}).obj n := ⟨z,h⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app f.comm n) zz).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app g.comm n) zz).symm
theorem low {d : ℕ} (hd : d ≤ 1) (z : (Δ[2] : SSet.{0}) _⦋d⦌) :
    z ∈ (SSet.boundary 2).obj _ := by
  apply (SSet.mem_boundary_iff_notMem_range z).2
  by_contra! h
  have hs : Function.Surjective z := by intro i; exact h i
  have hi := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at hi
  omega
/-- Explicit CSS/Reedy-left/Kan fixture: the same evaluation agrees on all
vertex/edge probes of both chosen input families yet sends them to distinct
*relative* 2-classes. There is no claim about absolute homotopy of the maps. -/
theorem insufficient (l m : ℕ) : ∃ (w : QHN.A _⦋0⦌) (hw : (QHN.ev l m).app _ w = QHN.base)
    (α β : QHN.R w),
    (∀ (d : ℕ) (_hd : d ≤ 1) (z : (Δ[2] : SSet.{0}) _⦋d⦌), α.map.app _ z = β.map.app _ z) ∧
    α.homotopyClass ≠ β.homotopyClass ∧
    (QHN.post (QHN.ev l m) hw α).homotopyClass ≠ (QHN.post (QHN.ev l m) hw β).homotopyClass := by
  obtain ⟨w,hw,α,β,h,h'⟩ := QHN.detected l m
  exact ⟨w,hw,α,β,fun _ hd z => agree_on_boundary α β z (low hd z),h,h'⟩
#print axioms insufficient
end
end QHQ
