import QFS
import QFU
import LeanFormalizations.Quasicategories.CategoricalEquivalences
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFV
noncomputable section
universe u
/-- The unmodified dependent evaluation over Δ[n] at 0 lifts against **every**
monomorphism of test simplicial sets. No strict-cartesian or Reedy-trivial
coefficient hypothesis is used. -/
theorem simplex_rlp {n : ℕ} {E : BisimplicialSet.{0}} (p : E ⟶ QFT.X n)
    (hp : IsReedyLeftFibration p) :
    (monomorphisms SSet.{0}).rlp (QFQ.ev p (QFT.root n)) := by
  intro K L r hr
  have : Mono r := hr
  exact QFS.actual_lifting p _ r (QFU.lifted p hp r)
theorem simplex_equivalence {n : ℕ} {E : BisimplicialSet.{0}} (p : E ⟶ QFT.X n)
    (hp : IsReedyLeftFibration p) : SSet.categoricalEquivalences (QFQ.ev p (QFT.root n)) :=
  SSet.categoricalEquivalence_of_rlp_monomorphisms (simplex_rlp p hp)
/-- The normalized inverse is a strict section and a coherent deformation
retraction over the strict fiber, not merely a pointwise inverse on vertices. -/
theorem simplex_section {n : ℕ} {E : BisimplicialSet.{0}} (p : E ⟶ QFT.X n)
    (hp : IsReedyLeftFibration p) :
    let e := QFQ.ev p (QFT.root n)
    ∃ (s : _ ⟶ _) (H : _ ⊗ SSet.coherentIso.{0} ⟶ _), s ≫ e = 𝟙 _ ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = e ≫ s ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 _ ∧ H ≫ e = fst _ _ ≫ e :=
  SSet.exists_coherentSection_of_rlp_monomorphisms (simplex_rlp p hp)
/-- A second independent class permits arbitrary bisimplicial bases and vertices,
but asks that the coefficient be Reedy *trivial*. -/
theorem trivial_equivalence {X E : BisimplicialSet.{u}} (p : E ⟶ X)
    (hp : IsReedyTrivialFibration p) (a : Vertex X) : SSet.categoricalEquivalences (QFQ.ev p a) :=
  SSet.categoricalEquivalence_of_rlp_monomorphisms (QFS.trivial_eval p hp a)
#print axioms simplex_rlp
#print axioms simplex_equivalence
#print axioms simplex_section
#print axioms trivial_equivalence
end
end QFV
