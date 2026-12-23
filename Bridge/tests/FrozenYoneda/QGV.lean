import QGU
import QFX
open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGV
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- Actual marked representable, arbitrary basepoint and Reedy-left coefficient.
The returned map is the pinned analytic evaluation, not a chosen inverse. -/
theorem evaluation {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    (monomorphisms SSet.{u}).rlp (covariantYonedaEvaluation p a) := by
  let i := horizontalInitialVertex.{u} 1
  have hi : leftAnodyneExtensions i := by simpa only [i,QGO.initial_edge] using leftAnodyneExtensions_initialEndpoint.{u}
  let q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (verticallyDiscrete.map i) p
  have hq := QGU.cylinder_weight i hi p hp q
  intro K L r hr
  let : Mono r := hr
  apply QGK.actual_lift_of_endpoint p a r
  apply (internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) (verticallyDiscrete.map i)
      (QFR.unionMap a r)) q).2
  exact (isReedyTrivialFibration_iff_rlp_monomorphisms _).1 hq _ (QFR.mono a r)
/-- In the coherent representable-family consumer environment, the actual
double application is a categorical equivalence. This does not interpret
arbitrary dependent function formation in a type-theoretic model. -/
theorem frozen {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    (a : Vertex X) (l m : Nat) :
    SSet.categoricalEquivalences (QFG.realize p a _ (𝟙 _) (QFG.bodySpine l m)) := by
  rw [QFG.map_eq]
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms (evaluation p hp a)
theorem frozen_extend {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    (a : Vertex X) (l m : Nat) {K L : SSet.{u}} (r : K ⟶ L) [Mono r]
    (φ : QFL.Fam p a K) (y : L ⟶ QFN.Fiber p a)
    (boundary : QFG.realize p a K φ (QFG.bodySpine l m) = r ≫ y) :
    ∃ ψ : QFL.Fam p a L, r ≫ ψ = φ ∧ QFG.realize p a L ψ (QFG.bodySpine l m) = y :=
  QFX.source_fill p a (evaluation p hp a) l m r φ y boundary
#print axioms evaluation
#print axioms frozen
#print axioms frozen_extend
end
end QGV
