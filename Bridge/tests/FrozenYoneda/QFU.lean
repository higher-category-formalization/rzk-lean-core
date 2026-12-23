import QFR
import QFT
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFU
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev extF := simplicialSpaceExternalProduct.{0}
abbrev atPoint (K : SSet.{0}) := (extF.obj Δ[0]).obj K
abbrev atBase (n : Nat) (K : SSet.{0}) := (extF.obj Δ[n]).obj K
def zIso (K : SSet.{0}) : verticalParameter K ≅ atPoint K := by
  change verticalParameter K ≅ vertexObject ⊗ verticalParameter K
  refine ⟨CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from _) (𝟙 _),
    CartesianMonoidalCategory.snd vertexObject (verticalParameter K),CartesianMonoidalCategory.lift_snd _ _,?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,CartesianMonoidalCategory.lift_fst,Category.id_comp]
    exact vertexObjectIsTerminal.hom_ext _ _
  · simp
def rIso (n : Nat) (K : SSet.{0}) : QFK.P (QFT.X n) (QFT.root n) K ≅ atBase n K := by
  have := QFT.projection_iso n
  exact (tensorRight (verticalParameter K)).mapIso (asIso (QFH.π (QFT.X n) (QFT.root n)))
theorem marked (n : Nat) : covariantRepresentableIdentityMap (QFT.X n) (QFT.root n) ≫ QFH.π (QFT.X n) (QFT.root n) =
    verticallyDiscrete.map (horizontalInitialVertex n) := by
  let X := QFT.X n
  let a := QFT.root n
  let t := QFF.Control.z
  apply (vertexMapEquiv X).injective
  rw [vertexMapEquiv_eq_app X _ t,vertexMapEquiv_eq_app X _ t]
  change (((QFH.π X a).app (op ⦋0⦌)).app (op ⦋0⦌)) (((covariantRepresentableIdentityMap X a).app (op ⦋0⦌)).app (op ⦋0⦌) t) = _
  rw [← vertexMapEquiv_eq_app, covariantRepresentableIdentityMap,Equiv.apply_symm_apply]
  exact covariantRepresentableProjection_identity X a
theorem i_intertwine (n : Nat) (K : SSet.{0}) :
    QFK.inc (QFT.X n) (QFT.root n) K ≫ (rIso n K).hom =
    (zIso K).hom ≫ (extF.map (horizontalInitialVertex n)).app K := by
  let T := verticalParameter K
  let v := vertexObjectIsTerminal.from T
  let i := covariantRepresentableIdentityMap (QFT.X n) (QFT.root n)
  let π := QFH.π (QFT.X n) (QFT.root n)
  let j := verticallyDiscrete.map (horizontalInitialVertex n)
  change CartesianMonoidalCategory.lift (v ≫ i) (𝟙 T) ≫ (π ▷ T) =
    CartesianMonoidalCategory.lift v (𝟙 T) ≫ (j ▷ T)
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc,CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst_assoc,Category.assoc] using congrArg (fun w => v ≫ w) (marked n)
  · simp
theorem p_intertwine (n : Nat) {K L : SSet.{0}} (r : K ⟶ L) :
    QFM.repTest (QFT.X n) (QFT.root n) r ≫ (rIso n L).hom =
      (rIso n K).hom ≫ (extF.obj Δ[n]).map r := by
  apply NatTrans.ext; funext h; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨x,k⟩
  rfl
theorem v_intertwine {K L : SSet.{0}} (r : K ⟶ L) :
    QFM.vreindex r ≫ (zIso L).hom = (zIso K).hom ≫ (extF.obj Δ[0]).map r := by
  apply NatTrans.ext; funext h; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro k
  apply Prod.ext
  · apply SSet.stdSimplex.objEquiv.injective
    exact SimplexCategory.isTerminalZero.hom_ext _ _
  · rfl
abbrev externalCell (n : Nat) {K L : SSet.{0}} (r : K ⟶ L) :=
  Functor.PushoutObjObj.ofHasPushout extF (horizontalInitialVertex n) r
def shape_iso (n : Nat) {K L : SSet.{0}} (r : K ⟶ L) :
    Arrow.mk (QFR.unionMap (QFT.root n) r) ≅ Arrow.mk (externalCell n r).ι := by
  let a := QFT.root n
  let I := QFK.inc (QFT.X n) a K
  let V := QFM.vreindex r
  let B := IsPushout.of_hasPushout I V
  let C := externalCell n r
  let e := rIso n K
  let f := zIso L
  have P : IsPushout ((extF.map (horizontalInitialVertex n)).app K) ((extF.obj Δ[0]).map r)
      (e.inv ≫ pushout.inl I V) (f.inv ≫ pushout.inr I V) :=
    B.of_iso (zIso K) e f (Iso.refl _) (i_intertwine n K) (v_intertwine r) (by simp) (by simp)
  refine Arrow.isoMk P.isoPushout (rIso n L) ?_
  apply P.hom_ext
  · change (e.inv ≫ pushout.inl I V) ≫ P.isoPushout.hom ≫ C.ι = _ ≫ QFR.unionMap a r ≫ _
    rw [P.inl_isoPushout_hom_assoc]
    change C.inl ≫ C.ι = _
    rw [C.inl_ι]
    rw [Category.assoc,show pushout.inl I V ≫ QFR.unionMap a r ≫ _ = _ from B.inl_desc_assoc _ _ _ _]
    exact (Iso.inv_hom_id_assoc e _).symm.trans (by rw [← p_intertwine])
  · change (f.inv ≫ pushout.inr I V) ≫ P.isoPushout.hom ≫ C.ι = _ ≫ QFR.unionMap a r ≫ _
    rw [P.inr_isoPushout_hom_assoc]
    change C.inr ≫ C.ι = _
    rw [C.inr_ι]
    rw [Category.assoc,show pushout.inr I V ≫ QFR.unionMap a r ≫ _ = _ from B.inr_desc_assoc _ _ _ _]
    exact (Iso.inv_hom_id_assoc f _).symm.trans (by rw [← i_intertwine])
theorem lifted {n : Nat} {E : BisimplicialSet.{0}} (p : E ⟶ QFT.X n) (hp : IsReedyLeftFibration p)
    {K L : SSet.{0}} (r : K ⟶ L) [Mono r] : HasLiftingProperty (QFR.unionMap (QFT.root n) r) p := by
  apply (HasLiftingProperty.iff_of_arrow_iso_left (shape_iso n r) p).2
  exact (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct (horizontalInitialVertex n) r p).1 (hp.2 n r inferInstance)
#print axioms marked
#print axioms shape_iso
#print axioms lifted
end
end QFU
