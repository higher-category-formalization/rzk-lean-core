import QGK
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation
open CategoryTheory Limits Opposite MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGL
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X) {A B C : SSet.{u}} (i : A ⟶ B) (j : B ⟶ C)
abbrev W := horizontalWeightedLimit
abbrev er (k : A ⟶ B) := horizontalRestriction E k
abbrev yr (k : A ⟶ B) := horizontalRestriction X k
abbrev mapE (D : SSet.{u}) := horizontalWeightedLimitMap p D
abbrev T {U V : SSet.{u}} (k : U ⟶ V) := relativeHorizontalRestrictionTarget p k
abbrev F {U V : SSet.{u}} (k : U ⟶ V) := pullback.fst (mapE p U) (horizontalRestriction X k)
abbrev S {U V : SSet.{u}} (k : U ⟶ V) := pullback.snd (mapE p U) (horizontalRestriction X k)
def down : T p j ⟶ T p (i ≫ j) := pullback.lift (F p j ≫ horizontalRestriction E i) (S p j) (by
  rw [Category.assoc,show horizontalRestriction E i ≫ mapE p A = mapE p B ≫ horizontalRestriction X i from ((horizontalRestrictionNatTrans i).naturality p).symm,← Category.assoc,pullback.condition,Category.assoc,horizontalRestriction_comp])
def across : T p (i ≫ j) ⟶ T p i := pullback.lift (F p (i ≫ j)) (S p (i ≫ j) ≫ horizontalRestriction X j) (by
  rw [pullback.condition,Category.assoc]
  exact congrArg (fun k => S p (i ≫ j) ≫ k) (horizontalRestriction_comp X i j))
theorem pair : IsPullback (F p j) (down p i j) (relativeHorizontalRestriction p i) (across p i j) := by
  apply IsPullback.mk'
  · apply pullback.hom_ext
    · simp [down,across,F,Category.assoc]
    · simp [down,across,S,F,Category.assoc,pullback.condition]
  · intro Z f g h k; apply pullback.hom_ext
    · exact h
    · have q := k =≫ S p (i ≫ j)
      simpa [down,S,Category.assoc] using q
  · intro Z f g h
    have hE := h =≫ F p i
    have hX := h =≫ S p i
    have Eeq : f ≫ horizontalRestriction E i = g ≫ F p (i ≫ j) := by
      simpa [across,F,Category.assoc] using hE
    have Xeq : f ≫ mapE p B = (g ≫ S p (i ≫ j)) ≫ horizontalRestriction X j := by
      simpa [across,S,Category.assoc] using hX
    let k := pullback.lift f (g ≫ S p (i ≫ j)) Xeq
    refine ⟨k,pullback.lift_fst _ _ _,?_⟩
    apply pullback.hom_ext <;> simp [k,down,F,S,Category.assoc,Eeq]
theorem factor : relativeHorizontalRestriction p j ≫ down p i j = relativeHorizontalRestriction p (i ≫ j) := by
  apply pullback.hom_ext
  · simp [down,F,Category.assoc,horizontalRestriction_comp]
  · simp [down,S,Category.assoc]
/-- Relative right cancellation: the first and composite horizontal restrictions
are trivial, the second horizontal map is mono, and the coefficient is Reedy
fibrant as a map. No Segal, complete, or absolute fibrancy assumption. -/
theorem cancel (hp : IsReedyFibration p) [Mono j]
    (hi : (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p i))
    (hij : (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p (i ≫ j))) :
    (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p j) := by
  have hKan := (SSet.modelCategoryQuillen.fibration_iff _).1
    ((isReedyFibration_iff_relativeHorizontalRestriction_mono p).1 hp j)
  change (fibrations SSet.{u}) (relativeHorizontalRestriction p j) at hKan
  rw [kanFibrations_eq_left_inf_right] at hKan
  exact rlp_monomorphisms_of_rightFibrations_of_rlp_comp _ _ hKan.2
    ((monomorphisms SSet.{u}).rlp.of_isPullback (pair p i j) hi)
    ((factor p i j).symm ▸ hij)
#print axioms pair
#print axioms factor
#print axioms cancel
end
end QGL
