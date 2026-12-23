import QGR
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import LeanFormalizations.Quasicategories.LeftRightFibrations
open CategoryTheory Limits Opposite MorphismProperty SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGS
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X)
theorem step {n : Nat} (i : Fin (n+2)) (hp : IsReedyLeftFibration p)
    (h : QGN.Good p (horn (n+1) i).ι) : QGN.Good p (horn (n+2) i.succ).ι := by
  let I := ({i}ᶜ : Set (Fin (n+2)))
  have hne : ∃ j : Fin (n+2), j ≠ i := by
    by_cases h0 : i = 0
    · exact ⟨Fin.last (n+1),by subst i; simp⟩
    · exact ⟨0,Ne.symm h0⟩
  let : Nonempty I := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let s : I → Finset (Fin (n+3)) := fun j => {j.val.succ}ᶜ
  have hs (j : I) : 0 ∈ s j := by exact Finset.mem_compl.mpr (fun h => Fin.succ_ne_zero j.val ((Finset.mem_singleton.mp h).symm))
  let JR := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (horn (n+1) i).ι)
  let f := JR ≫ (prefixPointJoinStdIso (n+1)).hom
  let : Mono JR := simplicialJoin_map_mono (𝟙 (Δ[0] : SSet.{u})) (horn (n+1) i).ι
  let : Mono f := inferInstanceAs (Mono (JR ≫ (prefixPointJoinStdIso (n+1)).hom))
  obtain ⟨hR,goodR⟩ := QGR.indexed p s hs hp (D:=Subcomplex.range f) (prefixPointJoinHorn_image i)
  let e := asIso (Subcomplex.toRange f)
  let a := QGP.mark hR ≫ e.inv
  have goodA := QGN.comp p (QGP.mark hR) e.inv goodR (QGP.good_iso p e.inv)
  apply QGN.rooted_union p a (prefixPointJoinHorn_isPushout i) _ hp goodA h
  rw [Category.assoc,prefixPointJoinHornToHorn_ι]
  change (QGP.mark hR ≫ e.inv) ≫ f = _
  have hfac : e.inv ≫ f = (Subcomplex.range f).ι := by
    exact (Iso.inv_comp_eq e).2 (Subcomplex.toRange_ι f).symm
  rw [Category.assoc,hfac,QGR.mark_ι]
theorem nonfinal (hp : IsReedyLeftFibration p) (n : Nat) (i : Fin (n+2)) (hi : i.val < n+1) :
    QGN.Good p (horn (n+1) i).ι := by
  induction n with
  | zero =>
    have eq : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
    subst i; exact QGR.zero_horn p hp 0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact QGR.zero_horn p hp _
    | succ i =>
      apply step p i hp
      exact ih i (by simpa using hi)
#print axioms step
#print axioms nonfinal
end
end QGS
