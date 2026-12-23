import QHA
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
open CategoryTheory CategoryTheory.Limits Opposite MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace QHB
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev cst := SimplicialObject.const (Type u)
def weight (X K : SSet.{u}) : horizontalWeightedLimit (verticallyDiscrete.obj X) K ≅ cst.obj (K ⟶ X) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro d e r
    apply ConcreteCategory.hom_ext; intro z
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro t; rfl)
-- A pullback of maps between constant simplicial sets is again constant.
def constantPullback {A B D : SSet.{u}} {X Y Z : Type u}
    (f : A ⟶ D) (g : B ⟶ D) (eA : A ≅ cst.obj X) (eB : B ≅ cst.obj Y) (eD : D ≅ cst.obj Z)
    (s : X ⟶ Z) (t : Y ⟶ Z)
    (hs : f ≫ eD.hom = eA.hom ≫ cst.map s) (ht : g ≫ eD.hom = eB.hom ≫ cst.map t) :
    pullback f g ≅ cst.obj (pullback s t) :=
  asIso (pullback.map _ _ _ _ eA.hom eB.hom eD.hom hs ht) ≪≫ (PreservesPullback.iso cst s t).symm
theorem discrete_reedy {X Y : SSet.{u}} (f : X ⟶ Y) : IsReedyFibration (verticallyDiscrete.map f) := by
  intro n
  let K := (∂Δ[n] : SSet.{u})
  let eA := weight X K
  let eY : (verticallyDiscrete.obj Y).obj (op ⦋n⦌) ≅ cst.obj (Y _⦋n⦌) := Iso.refl _
  let eD := weight Y K
  let s : (K ⟶ X) ⟶ (K ⟶ Y) := ↾fun k => k ≫ f
  let t : Y _⦋n⦌ ⟶ (K ⟶ Y) := ↾fun y => ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm y
  let e := constantPullback (horizontalWeightedLimitMap (verticallyDiscrete.map f) K)
    (matchingMap (verticallyDiscrete.obj Y) n) eA eY eD s t (by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro k
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro v; rfl) (by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro k; rfl)
  let r := relativeMatchingMap (verticallyDiscrete.map f) n
  let r' : cst.obj (X _⦋n⦌) ⟶ cst.obj (pullback s t) := r ≫ e.hom
  let comp : Arrow.mk r ≅ Arrow.mk r' := Arrow.isoMk (Iso.refl _) e (by simp [r'])
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp.arrow_mk_iso_iff comp).2
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (SSet.fibration_of_const r')))
theorem reedy_not_enough : IsReedyFibration QHA.p ∧
    ¬ (monomorphisms SSet.{0}).rlp (covariantYonedaEvaluation QHA.p QHA.a) :=
  ⟨discrete_reedy _, QHA.no_lifting⟩
/-- Failure is detected on connected components, not only by failure of a strict lifting test. -/
theorem not_surjective_components :
    ¬ Function.Surjective (SSet.mapπ₀ (covariantYonedaEvaluation QHA.p QHA.a)) := by
  intro surj
  obtain ⟨v, _⟩ := surj (SSet.π₀.mk (SSet.yonedaEquiv QHA.value))
  obtain ⟨t, _⟩ := SSet.π₀.mk_surjective v
  exact QHA.no_family (SSet.yonedaEquiv.symm t)
#print axioms not_surjective_components
#print axioms discrete_reedy
#print axioms reedy_not_enough
end
end QHB
