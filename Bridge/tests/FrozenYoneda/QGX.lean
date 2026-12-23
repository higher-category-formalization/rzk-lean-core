import QGW
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Limits Opposite MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGX
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev ev {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) := covariantYonedaEvaluation p a
abbrev A {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) := verticalSliceMappingSpace p (covariantRepresentableProjection X a)
theorem kan_fibration {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    Fibration (ev p a) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    ((antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms) _ (QGV.evaluation p hp a))
theorem mapping_space_is_kan {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    SSet.KanComplex (A p a) := by
  let : SSet.KanComplex (QFN.Fiber p a) := kanComplex_covariantYonedaFiber hp.1 a
  let : Fibration (ev p a) := kan_fibration p hp a
  exact isFibrant_of_fibration (ev p a)
/-- Every test point in the fiber has an actual contractible space of coherent
extensions, not just one lift; this is an assertion about the strict pullback. -/
theorem extensions_over {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    (a : Vertex X) {K : SSet.{u}} (value : K ⟶ QFN.Fiber p a) :
    (monomorphisms SSet.{u}).rlp (pullback.snd (ev p a) value) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback _ _) (QGV.evaluation p hp a)
theorem over_point {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    (a : Vertex X) (value : (Δ[0] : SSet.{u}) ⟶ QFN.Fiber p a) :
    let π := pullback.snd (ev p a) value
    ∃ (s : _ ⟶ _) (H : _ ⊗ SSet.coherentIso.{u} ⟶ _), s ≫ π = 𝟙 _ ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = π ≫ s ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 _ ∧ H ≫ π = fst _ _ ≫ π :=
  SSet.exists_coherentSection_of_rlp_monomorphisms (extensions_over p hp a value)
#print axioms kan_fibration
#print axioms mapping_space_is_kan
#print axioms extensions_over
#print axioms over_point
end
end QGX
