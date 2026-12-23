import NativeYonedaCovariantComparison
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
/-! Vertical counterpart of Shared's horizontally discrete Leibniz cotensor
argument (ReedyLeibnizCotensor). This one uses only Reedy fibrancy of a map
over an arbitrary base: no fibrancy condition is placed on the endpoints. -/
open CategoryTheory Limits Opposite Functor MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen
namespace NativeYoneda.Staged.VerticalSM7
open Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
def verticalIso {K L A B : SSet.{u}}
    (i : K ⟶ L) (j : A ⟶ B) :
    Arrow.mk (QFM.vreindex ((Arrow.mk i □ Arrow.mk j).hom)) ≅
      Arrow.mk (QFM.vreindex i) □ Arrow.mk (QFM.vreindex j) := by
  let V : SSet.{u} ⥤ BisimplicialSet.{u} := Functor.const _
  let : PreservesColimits V := inferInstanceAs (PreservesColimits (Functor.const _))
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

abbrev extProd {K L P Q : SSet.{u}} (h : K ⟶ L) (j : P ⟶ Q) :=
  (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct h j).ι
def reassoc {A B K L P Q : SSet.{u}} (r : A ⟶ B) (h : K ⟶ L) (j : P ⟶ Q) :
    (Arrow.mk (QFM.vreindex r) □ Arrow.mk (extProd h j)) ≅
      Arrow.mk (extProd h (Arrow.mk j □ Arrow.mk r).hom) := by
  let R := Arrow.mk (QFM.vreindex r)
  let H := Arrow.mk (verticallyDiscrete.map h)
  let J := Arrow.mk (QFM.vreindex j)
  change (R □ (H □ J)) ≅ H □ Arrow.mk (QFM.vreindex (Arrow.mk j □ Arrow.mk r).hom)
  exact (Arrow.PushoutProduct.braiding R (H □ J)) ≪≫ (Arrow.PushoutProduct.associator H J R) ≪≫
    (Arrow.pushoutProduct.obj H).mapIso (verticalIso j r).symm
theorem cotensor {A B : SSet.{u}} (r : A ⟶ B) (hr : SSet.anodyneExtensions r)
    {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyFibration p)
    (q : internalHom.PullbackObjObj (QFM.vreindex r) p) : IsReedyTrivialFibration q.π := by
  apply (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono _).2
  intro K L h hh P Q j hj
  let : Mono h := hh
  let : Mono j := hj
  let k := (Arrow.mk j □ Arrow.mk r).hom
  have hk : SSet.anodyneExtensions k :=
    SSet.anodyneExtensions_pushoutObjObjι (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j r) hr
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct h j q.π).2
  apply (internalHomAdjunction₂.hasLiftingProperty_iff (Functor.PushoutObjObj.ofHasPushout
    (curriedTensor BisimplicialSet.{u}) (QFM.vreindex r) (extProd h j)) q).1
  apply (HasLiftingProperty.iff_of_arrow_iso_left (reassoc r h j) p).2
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct h k p).1
  let : Fibration (relativeHorizontalRestriction p h) := (isReedyFibration_iff_relativeHorizontalRestriction_mono p).1 hp h
  exact hk _ (mem_fibrations _)
theorem lift {D H E X : BisimplicialSet.{u}} (c : D ⟶ H) [Mono c]
    {K L : SSet.{u}} (r : K ⟶ L) (hr : SSet.anodyneExtensions r)
    (p : E ⟶ X) (hp : IsReedyFibration p)
    (s : (curriedTensor BisimplicialSet.{u}).PushoutObjObj c (QFM.vreindex r)) : HasLiftingProperty s.ι p := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom (QFM.vreindex r) p
  let : HasLiftingProperty c q.π := (isReedyTrivialFibration_iff_rlp_monomorphisms _).1 (cotensor r hr p hp q) c inferInstance
  let e : Arrow.mk s.ι ≅ Arrow.mk s.flipTensor.ι := Arrow.isoMk (Iso.refl _) (β_ (verticalParameter L) H).symm (by simp)
  exact (HasLiftingProperty.iff_of_arrow_iso_left e p).2 ((internalHomAdjunction₂.hasLiftingProperty_iff s.flipTensor q).2 this)
end
end NativeYoneda.Staged.VerticalSM7
#print axioms NativeYoneda.Staged.VerticalSM7.cotensor
#print axioms NativeYoneda.Staged.VerticalSM7.lift
