import NativeYonedaStagedEvaluation
import NativeYonedaFamilyExtension
/-! Yoneda evaluation for the concrete source-shaped nested Π, including its
own strict variance in the parameter and lifts preserving prescribed data. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)

def reparamK {K L : SSet.{u}} (r : K ⟶ L) (F : direct a p L) : direct a p K where
  app t q z s w h := F.app ((map (QFM.vreindex r)).val t) q z s w h
  over _ _ _ _ _ _ := F.over _ _ _ _ _ _
  inside _ _ _ _ _ _ _ _ := F.inside _ _ _ _ _ _ _ _
  middle _ _ _ _ _ _ _ _ := F.middle _ _ _ _ _ _ _ _
  outside k t q z s w h := by rw [← (map (QFM.vreindex r)).natural k t]; exact F.outside _ _ _ _ _ _ _

theorem sections_reparam {K L : SSet.{u}} (r : K ⟶ L) (F : direct a p L) :
    (directSections a p K (reparamK a p r F)).val =
    (obj X a ◁ QFM.vreindex r) ≫ (directSections a p L F).val := by
  rfl

theorem native_reparam {K L : SSet.{u}} (r : K ⟶ L) (φ : L ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    ((verticalSliceMappingSpaceHomEquiv p _ K) (r ≫ φ)).val =
      obj X a ◁ QFM.vreindex r ≫ ((verticalSliceMappingSpaceHomEquiv p _ L) φ).val := by
  let V := verticalParameter K
  let A := Families.sample a V
  have n := congrArg (fun P : Families.Family a V p => P.val A) (Families.mappingFamilies_natural (a:=a) r φ)
  change Families.classify A ≫ _ = Families.classify (A.post _) ≫ _ at n
  rw [Families.classify_post, Families.sample_classify,Category.id_comp,Category.id_comp] at n
  exact n

theorem toMapping_reparam {K L : SSet.{u}} (r : K ⟶ L) (F : direct a p L) :
    toMapping a p K (reparamK a p r F) = r ≫ toMapping a p L F := by
  apply (verticalSliceMappingSpaceHomEquiv p _ K).injective
  apply Subtype.ext
  rw [native_reparam]
  rw [show verticalSliceMappingSpaceHomEquiv p _ K (toMapping a p K (reparamK a p r F)) = _ from
      Equiv.apply_symm_apply _ (directSections a p K (reparamK a p r F)),
    show verticalSliceMappingSpaceHomEquiv p _ L (toMapping a p L F) = _ from
      Equiv.apply_symm_apply _ (directSections a p L F)]
  exact sections_reparam a p r F

theorem result_reparam {K L : SSet.{u}} (r : K ⟶ L) (F : direct a p L) :
    result a p (reparamK a p r F) = r ≫ result a p F := by
  rw [evaluated,evaluated,toMapping_reparam,Category.assoc]

/-- Represent the literal source-stage evaluation by applying it to the
universal family. Its equality with geometric evaluation is proved. -/
def universal : verticalSliceMappingSpace p (fatProjection X a) ⟶ QFN.Fiber p a :=
  result a p ((toMapping a p _).symm (𝟙 _))

theorem exact_map : universal a p = fatEvaluation p a := by
  rw [universal,evaluated,Equiv.apply_symm_apply,Category.id_comp]

theorem universal_rlp (hX : IsCompleteSegalSpaceSpec X) (hp : IsReedyLeftFibration p) :
    (monomorphisms SSet.{u}).rlp (universal a p) := by
  rw [exact_map]; exact fatEvaluation_rlp hX p hp a

theorem universal_spaces (hX : IsCompleteSegalSpaceSpec X) (hp : IsReedyLeftFibration p) :
    IsIso (toKanHomotopyCategory.map (universal a p)) := by
  rw [exact_map]; exact fatEvaluation_spaces hX p hp a

/-- Both requested faces are strict equalities for the original staged
applications; the boundary family need not come from global points. -/
theorem relative (hX : IsCompleteSegalSpaceSpec X) (hp : IsReedyLeftFibration p)
    {K L : SSet.{u}} (r : K ⟶ L) [Mono r] (F : direct a p K)
    (y : L ⟶ QFN.Fiber p a) (hy : result a p F = r ≫ y) :
    ∃ G : direct a p L, reparamK a p r G = F ∧ result a p G = y := by
  let sq : CommSq (toMapping a p K F) r (fatEvaluation p a) y := ⟨(evaluated a p F).symm.trans hy⟩
  let := fatEvaluation_rlp hX p hp a r (inferInstance : Mono r)
  let G := (toMapping a p L).symm sq.lift
  have hg : toMapping a p L G = sq.lift := Equiv.apply_symm_apply _ _
  refine ⟨G,(toMapping a p K).injective ?_,?_⟩
  · rw [toMapping_reparam,hg,sq.fac_left]
  · rw [evaluated,hg,sq.fac_right]
end
end NativeYoneda.Staged
#print axioms NativeYoneda.Staged.toMapping_reparam
#print axioms NativeYoneda.Staged.universal_rlp
#print axioms NativeYoneda.Staged.universal_spaces
#print axioms NativeYoneda.Staged.relative
