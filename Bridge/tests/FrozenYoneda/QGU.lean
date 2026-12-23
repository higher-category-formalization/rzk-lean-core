import QGT
import LeanFormalizations.CompleteSegalSpaces.ReedyLeibnizCotensor
open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGU
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

-- Two structural isomorphisms below reproduce the private pasting helpers of
-- Shared db44b88, LeanFormalizations.CompleteSegalSpaces.ReedyLeibnizCotensor,
-- lines 43–80. No complete-Segal or isofibration hypothesis enters the pasting.
set_option backward.isDefEq.respectTransparency false in
private noncomputable def verticallyDiscretePushoutProductIso {K L A B : SSet.{u}}
    (i : K ⟶ L) (j : A ⟶ B) :
    Arrow.mk (verticallyDiscrete.map ((Arrow.mk i □ Arrow.mk j).hom)) ≅
      Arrow.mk (verticallyDiscrete.map i) □ Arrow.mk (verticallyDiscrete.map j) := by
  let V := verticallyDiscrete.{u}
  let : PreservesColimits V := verticallyDiscreteAdjRowZero.leftAdjoint_preservesColimits
  let s := V.map_isPushout (IsPushout.of_hasPushout (i ▷ A) (K ◁ j))
  refine Arrow.isoMk s.isoPushout (Iso.refl _) ?_
  apply s.hom_ext
  · simp only [Iso.refl_hom, Category.comp_id, IsPushout.inl_isoPushout_hom_assoc]
    change pushout.inl (V.map (i ▷ A)) (V.map (K ◁ j)) ≫
        pushout.desc (V.obj L ◁ V.map j) (V.map i ▷ V.obj B) _ =
      V.map (pushout.inl (i ▷ A) (K ◁ j)) ≫ V.map (pushout.desc (L ◁ j) (i ▷ B) _)
    rw [← V.map_comp, pushout.inl_desc, pushout.inl_desc]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, IsPushout.inr_isoPushout_hom_assoc]
    change pushout.inr (V.map (i ▷ A)) (V.map (K ◁ j)) ≫
        pushout.desc (V.obj L ◁ V.map j) (V.map i ▷ V.obj B) _ =
      V.map (pushout.inr (i ▷ A) (K ◁ j)) ≫ V.map (pushout.desc (L ◁ j) (i ▷ B) _)
    rw [← V.map_comp, pushout.inr_desc, pushout.inr_desc]
    rfl

set_option backward.isDefEq.respectTransparency false in
private noncomputable def exteriorPushoutProductAssocIso {K L A B P Q : SSet.{u}}
    (i : K ⟶ L) (h : A ⟶ B) (j : P ⟶ Q) :
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
      (verticallyDiscrete.map i)
      (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct h j).ι).ι ≅
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct
      ((Arrow.mk i □ Arrow.mk h).hom) j).ι := by
  let I := Arrow.mk (verticallyDiscrete.map i)
  let H := Arrow.mk (verticallyDiscrete.map h)
  let J := Arrow.mk (horizontalColumnFunctors.flip.map (verticallyDiscrete.map j))
  change (I □ (H □ J)) ≅ Arrow.mk (verticallyDiscrete.map ((Arrow.mk i □ Arrow.mk h).hom)) □ J
  exact (MonoidalCategory.Arrow.PushoutProduct.associator I H J).symm ≪≫
    ((MonoidalCategory.Arrow.pushoutProduct.mapIso (verticallyDiscretePushoutProductIso i h).symm).app J)


theorem cylinder_weight {K L : SSet.{u}} {E X : BisimplicialSet.{u}} (i : K ⟶ L)
    (hi : leftAnodyneExtensions i) (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj (verticallyDiscrete.map i) p) :
    IsReedyTrivialFibration sq.π := by
  apply (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono _).2
  intro A B h hh U V j hj
  let : Mono h := hh
  let : Mono j := hj
  let T := relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) j
  let k := (Arrow.mk i □ Arrow.mk h).hom
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct h j sq.π).2
  apply (internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) (verticallyDiscrete.map i)
      (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct h j).ι) sq).1
  apply (HasLiftingProperty.iff_of_arrow_iso_left (exteriorPushoutProductAssocIso i h j) p).2
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct k j p).1
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p k j).2
  apply (HasLiftingProperty.iff_of_arrow_iso_left
    (MonoidalCategory.Arrow.PushoutProduct.braiding (Arrow.mk i) (Arrow.mk h)) T).2
  exact leftAnodyneExtensions_cartesianPushoutProduct hi
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) h i) T (QGT.transpose_left p hp j)
#print axioms cylinder_weight
end
end QGU
