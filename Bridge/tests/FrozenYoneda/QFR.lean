import QFQ
import Mathlib.CategoryTheory.Limits.Types.Pushouts
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFR
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
variable {X : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L)
theorem cut : IsPullback (QFK.inc X a K) (QFM.vreindex r) (QFM.repTest X a r) (QFK.inc X a L) := by
  apply IsPullback.mk' (QFM.commute_id X a r)
  · intro T f g h _
    have := QFQ.inc_mono X a K
    exact (cancel_mono _).mp h
  · intro T f g h
    let s := f ≫ QFK.forget X a K
    have hs : s ≫ QFM.vreindex r = g := by
      have e := h =≫ QFK.forget X a L
      simpa [s,QFK.forget,QFK.inc,QFM.repTest,Category.assoc] using e
    refine ⟨s,?_,hs⟩
    apply CartesianMonoidalCategory.hom_ext
    · have e := h =≫ CartesianMonoidalCategory.fst (QFH.rep X a) (verticalParameter L)
      have d : s ≫ vertexObjectIsTerminal.from _ = g ≫ vertexObjectIsTerminal.from _ := vertexObjectIsTerminal.hom_ext _ _
      simp only [QFM.repTest,QFK.inc,Category.assoc,CartesianMonoidalCategory.lift_fst] at e ⊢
      rw [← Category.assoc,d,Category.assoc,← e]
    · change s ≫ QFK.inc X a K ≫ QFK.forget X a K = _
      simp [s,QFK.forget,QFK.inc]
theorem param_mono [Mono r] : Mono (QFM.vreindex r) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro n
  exact inferInstanceAs (Mono r)
theorem rep_mono [Mono r] : Mono (QFM.repTest X a r) := by
  have hr := param_mono r
  constructor
  intro T f g h
  apply CartesianMonoidalCategory.hom_ext
  · simpa [QFM.repTest,Category.assoc] using h =≫ CartesianMonoidalCategory.fst (QFH.rep X a) (verticalParameter L)
  · apply (cancel_mono (QFM.vreindex r)).mp
    simpa [QFM.repTest,Category.assoc] using h =≫ QFK.forget X a L
abbrev bd := pushout (QFK.inc X a K) (QFM.vreindex r)
abbrev unionMap : bd a r ⟶ QFK.P X a L := (IsPushout.of_hasPushout (QFK.inc X a K) (QFM.vreindex r)).desc (QFM.repTest X a r) (QFK.inc X a L) (QFM.commute_id X a r)
theorem mono [Mono r] : Mono (unionMap a r) := by
  have := QFQ.inc_mono X a L
  have := rep_mono a r
  apply (NatTrans.mono_iff_mono_app _).2; intro n
  apply (NatTrans.mono_iff_mono_app _).2; intro d
  let F := ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj n) ⋙ ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
  let sq := IsPushout.of_hasPushout (QFK.inc X a K) (QFM.vreindex r)
  change Mono (F.map (unionMap a r))
  apply Types.mono_of_isPushout_of_isPullback (F.map_isPushout sq) (F.map_isPullback (cut a r))
  · rw [← F.map_comp]; exact congrArg F.map (sq.inl_desc _ _ _)
  · rw [← F.map_comp]; exact congrArg F.map (sq.inr_desc _ _ _)
  · intro x y _ _ h
    exact (CategoryTheory.mono_iff_injective (F.map (QFK.inc X a L))).1 inferInstance h
theorem lifting {E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyTrivialFibration p) [Mono r] :
    HasLiftingProperty (unionMap a r) p :=
  (isReedyTrivialFibration_iff_rlp_monomorphisms p).1 hp _ (mono a r)
#print axioms cut
#print axioms mono
#print axioms lifting
end
end QFR
