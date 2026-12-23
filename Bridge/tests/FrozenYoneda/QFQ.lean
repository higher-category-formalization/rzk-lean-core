import QFN
import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting
open CategoryTheory Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFQ
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
abbrev ev {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) := covariantYonedaEvaluation p a
def liftPoint {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (y : K ⟶ QFN.Fiber p a) := (verticalParameterHomEquiv K E).symm (y ≫ pullback.fst _ _)
theorem liftPoint_zero {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (y : K ⟶ QFN.Fiber p a) : (liftPoint p a y).app (op ⦋0⦌) = y ≫ pullback.fst _ _ :=
  (verticalParameterHomEquiv K E).apply_symm_apply _
theorem inc_mono (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) : Mono (QFK.inc X a K) := by
  have h : QFK.inc X a K ≫ QFK.forget X a K = 𝟙 _ := CartesianMonoidalCategory.lift_snd _ _
  have : IsSplitMono (QFK.inc X a K) := ⟨⟨QFK.forget X a K,h⟩⟩
  infer_instance
theorem overPoint {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (y : K ⟶ QFN.Fiber p a) : CommSq (liftPoint p a y) (QFK.inc X a K) p (QFM.xf X a K) := by
  constructor
  apply (verticalParameterHomEquiv K X).injective
  change (liftPoint p a y).app (op ⦋0⦌) ≫ p.app _ = (QFK.inc X a K).app (op ⦋0⦌) ≫ (QFM.xf X a K).app _
  rw [liftPoint_zero,Category.assoc,pullback.condition,QFK.inc_row]
  change y ≫ pullback.snd _ _ ≫ SSet.const a = CartesianMonoidalCategory.lift (QFH.idSection a K).val (𝟙 _) ≫ CartesianMonoidalCategory.fst _ _ ≫ (QFH.π X a).app _
  rw [CartesianMonoidalCategory.lift_fst_assoc,(QFH.idSection a K).property]
  simp [SSet.comp_const]
theorem sectionAt {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (hp : HasLiftingProperty (QFK.inc X a K) p) (y : K ⟶ QFN.Fiber p a) :
    ∃ φ : QFL.Fam p a K, φ ≫ ev p a = y := by
  let sq := overPoint p a y
  let F : {g : QFK.P X a K ⟶ E // g ≫ p = QFM.xf X a K} := ⟨sq.lift,sq.fac_right⟩
  let φ := (verticalSliceMappingSpaceHomEquiv p (QFH.π X a) K).symm F
  refine ⟨φ,?_⟩
  apply pullback.hom_ext
  · change (φ ≫ covariantYonedaEvaluation p a) ≫ pullback.fst _ _ = _
    rw [← QFM.identityLift]
    have hu : QFL.unc φ = sq.lift := congrArg Subtype.val ((verticalSliceMappingSpaceHomEquiv p (QFH.π X a) K).apply_symm_apply F)
    rw [hu]
    exact (NatTrans.congr_app sq.fac_left (op ⦋0⦌)).trans (liftPoint_zero p a y)
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
theorem split_result {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyTrivialFibration p) (a : Vertex X) :
    IsSplitEpi (ev p a) := by
  let F := QFN.Fiber p a
  have h := (isReedyTrivialFibration_iff_rlp_monomorphisms p).1 hp (QFK.inc X a F) (inc_mono X a F)
  obtain ⟨φ,e⟩ := sectionAt p a h (𝟙 F)
  exact ⟨⟨φ,e⟩⟩
#print axioms inc_mono
#print axioms overPoint
#print axioms sectionAt
#print axioms split_result
end
end QFQ
