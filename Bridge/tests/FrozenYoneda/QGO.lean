import QGN
open CategoryTheory Limits Opposite MorphismProperty SSet
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGO
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
theorem initial_edge : horizontalInitialVertex.{u} 1 = stdSimplex.δ (1 : Fin 2) := by
  apply congrArg stdSimplex.map; apply SimplexCategory.Hom.ext_zero_left; rfl
include hp
theorem initial_horn : QGN.Good p (horn 2 (0 : Fin 3)).ι := by
  apply QGN.rooted_union p (horizontalInitialVertex 1) horn₂₀.isPushout _ hp (hp.2 1)
  · rw [← initial_edge]; exact hp.2 1
  · rw [Category.assoc, horn.ι_ι]
    change stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = stdSimplex.map _; rw [← Functor.map_comp]
    apply congrArg stdSimplex.map; apply SimplexCategory.Hom.ext_zero_left; rfl
theorem inner_horn : QGN.Good p (horn 2 (1 : Fin 3)).ι := by
  apply QGN.rooted_union p (horizontalInitialVertex 1) horn₂₁.isPushout _ hp (hp.2 1)
  · rw [← initial_edge]; exact hp.2 1
  · rw [Category.assoc, horn.ι_ι]
    change stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = stdSimplex.map _; rw [← Functor.map_comp]
    apply congrArg stdSimplex.map; apply SimplexCategory.Hom.ext_zero_left; rfl
#print axioms initial_horn
#print axioms inner_horn
end
end QGO
