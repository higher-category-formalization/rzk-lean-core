import NativeYonedaPrefixContraction
open CategoryTheory Limits Opposite Functor MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory
namespace NativeYoneda.Staged.Prefix
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L)
abbrev shape := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) (fatMarkMap X a) (QFM.vreindex r)

def prod_retract : RetractArrow (shape a r).ι ((Arrow.mk (QGH.endpoint 0) □ Arrow.mk (shape a r).ι).hom) := by
  let A := Arrow.mk (QGH.endpoint.{u} 0)
  let B := Arrow.mk (fatMarkMap X a)
  let R := Arrow.mk (QFM.vreindex r)
  let F := Arrow.pushoutProduct.flip.obj R
  let hr : Retract (F.obj B) (F.obj (A □ B)) := Retract.map (retract a) F
  exact hr.trans (Retract.ofIso (Arrow.PushoutProduct.associator A B R))

theorem mono_shape [Mono r] : Mono (shape a r).ι := by
  let m := fatMarkMap X a
  let : Mono m := ⟨fun f g _ => vertexObjectIsTerminal.hom_ext f g⟩
  apply (NatTrans.mono_iff_mono_app _).2; intro n
  let : Mono (m.app n) := (NatTrans.mono_iff_mono_app m).1 inferInstance n
  let : Mono ((QFM.vreindex r).app n) := inferInstanceAs (Mono r)
  let S := shape a r
  let row : (curriedTensor SSet.{u}).PushoutObjObj (m.app n) ((QFM.vreindex r).app n) := {
    pt := S.pt.obj n
    inl := S.inl.app n
    inr := S.inr.app n
    isPushout := S.isPushout.app n
    ι := S.ι.app n
    inl_ι := NatTrans.congr_app S.inl_ι n
    inr_ι := NatTrans.congr_app S.inr_ι n }
  exact SSet.mono_pushoutProduct row

/-- All base spaces X, no fibrancy/Segal/completeness on X. The left
fibration over X supplies the relative initial-vertex cylinder fillers. -/
theorem lift_shape [Mono r] (p : E ⟶ X) (hp : IsReedyLeftFibration p) :
    HasLiftingProperty (shape a r).ι p := by
  let i := horizontalInitialVertex.{u} 1
  have hi : leftAnodyneExtensions i := by
    simpa only [i,QGO.initial_edge] using leftAnodyneExtensions_initialEndpoint.{u}
  let q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (verticallyDiscrete.map i) p
  have hq := QGU.cylinder_weight i hi p hp q
  have h : HasLiftingProperty ((Arrow.mk (QGH.endpoint 0) □ Arrow.mk (shape a r).ι).hom) p := by
    apply (internalHomAdjunction₂.hasLiftingProperty_iff
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) (verticallyDiscrete.map i)
        (shape a r).ι) q).2
    exact (isReedyTrivialFibration_iff_rlp_monomorphisms _).1 hq _ (mono_shape a r)
  exact (prod_retract a r).leftLiftingProperty p
end
end NativeYoneda.Staged.Prefix
#print axioms NativeYoneda.Staged.Prefix.prod_retract
#print axioms NativeYoneda.Staged.Prefix.lift_shape
