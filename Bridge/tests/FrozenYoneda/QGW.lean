import QGV
import QFY
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGW
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- After inverting weak homotopy equivalences (spaces, not just categories). -/
theorem spaces {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    (a : Vertex X) (l m : Nat) :
    IsIso (toKanHomotopyCategory.map (QFG.realize p a _ (𝟙 _) (QFG.bodySpine l m))) :=
  isIso_toKanHomotopyCategory_map_of_categoricalEquivalences (QGV.frozen p hp a l m)
/-- One coherent inverse on the space of families. The first triangle holds
strictly, the second by one single simplicial homotopy over the actual fiber. -/
theorem inverse {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    (a : Vertex X) (l m : Nat) :
    let e := QFG.realize p a _ (𝟙 _) (QFG.bodySpine l m)
    ∃ (s : _ ⟶ _) (H : _ ⊗ SSet.coherentIso.{u} ⟶ _), s ≫ e = 𝟙 _ ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = e ≫ s ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 _ ∧ H ≫ e = fst _ _ ≫ e := by
  dsimp only; rw [QFG.map_eq]
  exact SSet.exists_coherentSection_of_rlp_monomorphisms (QGV.evaluation p hp a)
#print axioms spaces
#print axioms inverse
end
end QGW
