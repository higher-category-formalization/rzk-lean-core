import QGJ
import QFS
import Mathlib.CategoryTheory.Monoidal.PushoutProduct
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGK
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev V (K : SSet.{u}) := verticalParameter K
def pad (K : SSet.{u}) : V K ≅ vertexObject ⊗ V K := by
  refine ⟨CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from _) (𝟙 _),
    CartesianMonoidalCategory.snd vertexObject (V K),CartesianMonoidalCategory.lift_snd _ _,?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,CartesianMonoidalCategory.lift_fst,Category.id_comp]
    exact vertexObjectIsTerminal.hom_ext _ _
  · simp
theorem pad_j {X : BisimplicialSet.{u}} (a : Vertex X) (K : SSet.{u}) :
    (pad K).hom ≫ (QGJ.j a ▷ V K) = QFK.inc X a K := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [pad,QFK.inc,QGJ.j]
theorem pad_r {K L : SSet.{u}} (r : K ⟶ L) :
    QFM.vreindex r ≫ (pad L).hom = (pad K).hom ≫ vertexObject ◁ QFM.vreindex r := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [pad,Category.assoc,CartesianMonoidalCategory.whiskerLeft_fst,CartesianMonoidalCategory.lift_fst]
    apply vertexObjectIsTerminal.hom_ext
  · simp [pad]
theorem rep_r {X : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L) :
    QFM.repTest X a r = QFH.rep X a ◁ QFM.vreindex r := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [QFM.repTest]
def shape {X : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L) :
    Arrow.mk (QFR.unionMap a r) ≅ (Arrow.mk (QGJ.j a) □ Arrow.mk (QFM.vreindex r)) := by
  let I := QFK.inc X a K
  let V' := QFM.vreindex r
  let B := IsPushout.of_hasPushout I V'
  let C := Functor.PushoutObjObj.ofHasPushout (curriedTensor _) (QGJ.j a) V'
  have P : IsPushout (QGJ.j a ▷ V K) (vertexObject ◁ V')
      (pushout.inl I V') ((pad L).inv ≫ pushout.inr I V') := by
    simpa only [Iso.refl_inv,Category.id_comp] using
      B.of_iso (pad K) (Iso.refl _) (pad L) (Iso.refl _)
        (show I ≫ (Iso.refl _).hom = _ from (Category.comp_id I).trans (pad_j a K).symm)
        (pad_r r) (by simp) (by simp)
  refine Arrow.isoMk P.isoPushout (Iso.refl _) ?_
  apply P.hom_ext
  · rw [P.inl_isoPushout_hom_assoc]
    change C.inl ≫ C.ι = (pushout.inl I V' ≫ _) ≫ (Iso.refl _).hom
    rw [C.inl_ι,Iso.refl_hom,Category.comp_id]
    change (QFH.rep X a ◁ V') = pushout.inl I V' ≫ QFR.unionMap a r
    exact (rep_r a r).symm.trans (B.inl_desc _ _ _).symm
  · rw [P.inr_isoPushout_hom_assoc]
    change C.inr ≫ C.ι = (((pad L).inv ≫ pushout.inr I V') ≫ _) ≫ (Iso.refl _).hom
    rw [C.inr_ι,Iso.refl_hom,Category.comp_id,Category.assoc]
    change (QGJ.j a ▷ V L) = (pad L).inv ≫ pushout.inr I V' ≫ QFR.unionMap a r
    rw [show pushout.inr I V' ≫ QFR.unionMap a r = QFK.inc X a L from B.inr_desc _ _ _,← pad_j,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

def cylinderRetract {X : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L) :
    RetractArrow (QFR.unionMap a r) ((Arrow.mk (QGH.endpoint 0) □ Arrow.mk (QFR.unionMap a r)).hom) := by
  let A := Arrow.mk (QGH.endpoint.{u} 0)
  let B := Arrow.mk (QGJ.j a)
  let D := Arrow.mk (QFM.vreindex r)
  let F := Arrow.pushoutProduct.flip.obj D
  let hr : Retract (F.obj B) (F.obj (A □ B)) := Retract.map (QGJ.retract a) F
  exact (Retract.ofIso (shape a r)).trans (hr.trans
    ((Retract.ofIso (Arrow.PushoutProduct.associator A B D)).trans
      (Retract.ofIso ((Arrow.pushoutProduct.obj A).mapIso (shape a r).symm))))
theorem actual_lift_of_endpoint {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    {K L : SSet.{u}} (r : K ⟶ L)
    (h : HasLiftingProperty ((Arrow.mk (QGH.endpoint 0) □ Arrow.mk (QFR.unionMap a r)).hom) p) :
    HasLiftingProperty r (covariantYonedaEvaluation p a) := by
  have := h
  exact QFS.actual_lifting p a r ((cylinderRetract a r).leftLiftingProperty p)
#print axioms cylinderRetract
#print axioms actual_lift_of_endpoint
end
end QGK
