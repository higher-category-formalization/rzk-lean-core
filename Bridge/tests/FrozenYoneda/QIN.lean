import QIM
import QGW
/-! A backend-independent, contravariant fully faithful *mapping-space*
comparison for the chosen pair, without assuming a globally defined
enriched Yoneda functor. -/
open CategoryTheory Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QIN
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (X : BisimplicialSet.{u}) (b a : Vertex X)
theorem all_monos (hX : IsSegalSpace X) :
    (monomorphisms SSet.{u}).rlp (QIM.evaluation X b a) :=
  (monomorphisms SSet.{u}).rlp.comp_mem _ _
    (QGV.evaluation _ (isReedyLeftFibration_covariantRepresentableProjection hX b) a)
    (rlp_of_isIso _ (QIM.fiberIso X b a).hom)
theorem spaces (hX : IsSegalSpace X) :
    IsIso (toKanHomotopyCategory.map (QIM.evaluation X b a)) :=
  isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (SSet.categoricalEquivalence_of_rlp_monomorphisms (all_monos X b a hX))
theorem actual_edge :
    QIM.evaluation X b a ≫ QIM.opj X b a =
      covariantYonedaEvaluation (QFH.π X b) a ≫ QIM.fp X b a ≫ QIM.J X b := by
  change (_ ≫ QIM.toOrdered X b a) ≫ _ = _
  rw [Category.assoc,QIM.to_projection]
theorem identity :
    (covariantRepresentableIdentitySection X a ≫ QIM.evaluation X a a) ≫ QIM.opj X a a =
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) ≫ X.σ 0 := by
  rw [Category.assoc,actual_edge,← Category.assoc (covariantYonedaEvaluation _ _) _ _,
    ← Category.assoc,covariantYonedaEvaluation_identity]
  have idpoint : verticalPoint (covariantRepresentableIdentityMap X a) =
      (SSet.const (covariantRepresentableIdentity X a) : (Δ[0] : SSet.{u}) ⟶ _) := by
    apply SSet.yonedaEquiv.injective
    rw [verticalPoint,SSet.yonedaEquiv_comp,SSet.yonedaEquiv_const,← vertexMapEquiv_eq_app,
       covariantRepresentableIdentityMap,Equiv.apply_symm_apply]
  rw [idpoint,SSet.const_comp,SSet.const_comp]
  congr 1
  change ((covariantRepresentableObjEquiv X a 0 _) (covariantRepresentableIdentity X a)).val = _
  rw [← QFE.columnId_zero,QFE.columnId_read,vertexInColumn_zero]
namespace Walking
abbrev W := QFT.X 1
abbrev v (i : Fin 2) : Vertex W := SSet.stdSimplex.obj₀Equiv.symm i
abbrev Fams (i j : Fin 2) := verticalSliceMappingSpace (QFH.π W (v j)) (QFH.π W (v i))
/-- There is an actual simplicial point in Map_over(X)(R_1,R_0);
use the inverse of the concrete isomorphism R_0 → Δ[1]. -/
def good : (Δ[0] : SSet.{0}) ⟶ Fams 1 0 := by
  let proj := QFH.π W (v 0)
  let : IsIso proj := QFT.projection_iso 1
  refine (verticalSliceMappingSpaceHomEquiv proj (QFH.π W (v 1)) (Δ[0] : SSet.{0})).symm ?_
  exact ⟨CartesianMonoidalCategory.fst _ _ ≫ QFH.π W (v 1) ≫ inv proj, by
    rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩
/-- The swapped hom cannot receive a point: an edge 1→0 in Δ[1]
would violate monotonicity. The test is on the actual represented pair. -/
theorem reject (u : (Δ[0] : SSet.{0}) ⟶ Fams 0 1) : False := by
  let h := u ≫ QIM.evaluation W (v 1) (v 0)
  let t := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let d := (op ⦋0⦌)
  let s := orderedMappingSpaceObjEquiv W (v 1) (v 0) d t (h.app d t)
  have l : SSet.stdSimplex.asOrderHom s.val 0 = 1 :=
    congrArg SSet.stdSimplex.obj₀Equiv s.property.1
  have r : SSet.stdSimplex.asOrderHom s.val 1 = 0 :=
    congrArg SSet.stdSimplex.obj₀Equiv s.property.2
  have q := (SSet.stdSimplex.asOrderHom s.val).monotone (show (0 : Fin 2) ≤ 1 by decide)
  have impossible : (1 : Fin 2) ≤ 0 := by simpa only [l,r] using q
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) impossible
end Walking
#print axioms Walking.good
#print axioms Walking.reject
#print axioms all_monos
#print axioms spaces
#print axioms identity
end
end QIN
