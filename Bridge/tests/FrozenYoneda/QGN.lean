import QGM
import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestrictionTranspose
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
open CategoryTheory Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGN
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X)
abbrev Good {A B : SSet.{u}} (i : A ⟶ B) := (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p i)
theorem push {A B C D : SSet.{u}} {s : A ⟶ B} {i : A ⟶ C} {k : B ⟶ D} {t : C ⟶ D}
    (sq : IsPushout s i k t) (hi : Good p i) : Good p k := by
  intro U V r hr
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p k r).2
  let : HasLiftingProperty i (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) r) :=
    (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p i r).1 (hi r hr)
  exact sq.hasLiftingProperty _
theorem comp {A B C : SSet.{u}} (i : A ⟶ B) (j : B ⟶ C)
    (hi : Good p i) (hj : Good p j) : Good p (i ≫ j) := by
  intro U V r hr
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p (i ≫ j) r).2
  let : HasLiftingProperty i (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) r) :=
    (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p i r).1 (hi r hr)
  let : HasLiftingProperty j (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) r) :=
    (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p j r).1 (hj r hr)
  infer_instance
theorem rooted_union {B C D : SSet.{u}} {n : Nat}
    (α : (Δ[0] : SSet.{u}) ⟶ B) {A : SSet.{u}} {s : A ⟶ B} {i : A ⟶ C}
    {k : B ⟶ D} {t : C ⟶ D} (sq : IsPushout s i k t) (m : D ⟶ Δ[n]) [Mono m]
    (hp : IsReedyLeftFibration p) (hα : Good p α) (hi : Good p i)
    (heq : (α ≫ k) ≫ m = horizontalInitialVertex n) : Good p m := by
  apply QGL.cancel p (α ≫ k) m hp.1 (comp p α k hα (push p sq hi))
  rw [heq]; exact hp.2 n
#print axioms push
#print axioms comp
#print axioms rooted_union
end
end QGN
