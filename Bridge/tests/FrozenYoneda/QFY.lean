import QFX
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
open CategoryTheory
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFY
universe u
theorem rooted_weak {n : ℕ} {E : BisimplicialSet.{0}} (p : E ⟶ QFT.X n)
    (hp : IsReedyLeftFibration p) (l m : ℕ) :
    IsIso (toKanHomotopyCategory.map (QFG.realize p (QFT.root n) _ (𝟙 _) (QFG.bodySpine l m))) :=
  isIso_toKanHomotopyCategory_map_of_categoricalEquivalences (QFX.rooted_source p hp l m)
theorem trivial_weak {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyTrivialFibration p) (a : Vertex X) (l m : ℕ) :
    IsIso (toKanHomotopyCategory.map (QFG.realize p a _ (𝟙 _) (QFG.bodySpine l m))) :=
  isIso_toKanHomotopyCategory_map_of_categoricalEquivalences (QFX.trivial_source p hp a l m)
#print axioms rooted_weak
#print axioms trivial_weak
end QFY
