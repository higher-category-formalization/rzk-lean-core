import QGS
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGT
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
theorem transpose_left {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    {A B : SSet.{u}} (r : A ⟶ B) [Mono r] :
    leftFibrations (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) r) := by
  rintro _ _ _ ⟨i,hi⟩
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p _ r).1
  exact QGS.nonfinal p hp _ i hi r (show Mono r from inferInstance)
theorem left_weight {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    {K L : SSet.{u}} (i : K ⟶ L) (hi : leftAnodyneExtensions i) : QGN.Good p i := by
  intro A B r hr
  let : Mono r := hr
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p i r).2
  exact hi _ (transpose_left p hp r)
#print axioms transpose_left
#print axioms left_weight
end
end QGT
