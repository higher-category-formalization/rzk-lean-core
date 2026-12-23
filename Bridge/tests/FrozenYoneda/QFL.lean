import QFK
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFL
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable section
/-- The preferred edge from the identity to an arrow projects to that very
arrow, not merely a path with its endpoints. -/
theorem contraction_projection (X : BisimplicialSet.{u}) (a : Vertex X) :
    QFK.contraction X a ≫ (QFH.π X a).app (op ⦋1⦌) = QFH.forgetJoin X a 0 := by
  have v : (QFH.π X a).app (op ⦋1⦌) = QFH.forgetJoin X a 1 ≫ X.δ (0 : Fin 3) := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    exact covariantRepresentableProjection_objEquiv X a 1 d s
  rw [v,← Category.assoc]
  change (QFH.rebuild X a 1 _ _ _ ≫ QFH.forgetJoin X a 1) ≫ _ = _
  rw [QFH.rebuild_forget,Category.assoc,SimplicialObject.δ_comp_σ_self' X (by decide : (0 : Fin 3) = (0 : Fin 2).castSucc),Category.comp_id]

abbrev Fam {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (K : SSet.{u}) :=
  K ⟶ verticalSliceMappingSpace p (QFH.π X a)
noncomputable abbrev unc {X E : BisimplicialSet.{u}} {p : E ⟶ X} {a : Vertex X} {K : SSet.{u}} (φ : Fam p a K) :=
  (verticalSliceMappingSpaceHomEquiv p (QFH.π X a) K φ).val
def pair {X : BisimplicialSet.{u}} {a : Vertex X} {K : SSet.{u}} (n : Nat) (g : K ⟶ QFH.row (QFH.rep X a) n) :
    K ⟶ QFH.row (QFK.P X a K) n := CartesianMonoidalCategory.lift g (𝟙 K)
theorem pair_face {X : BisimplicialSet.{u}} {a : Vertex X} {K : SSet.{u}}
    (g : K ⟶ QFH.row (QFH.rep X a) 1) (i : Fin 2) :
    pair 1 g ≫ (QFK.P X a K).δ i = pair 0 (g ≫ (QFH.rep X a).δ i) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro k; rfl
theorem eval_row {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}} (z : K ⟶ QFH.row X 0)
    (φ : Fam p a K) (s : QFH.Sections X a K z) :
    (QFH.applyAt p a z φ s).val = pair 0 s.val ≫ (unc φ).app (op ⦋0⦌) := by
  let A := QFH.rep X a
  let e := verticalParameterHomEquiv K A
  have h : (e.symm s.val).app (op ⦋0⦌) = s.val := e.apply_symm_apply s.val
  let k : verticalParameter K ⟶ QFK.P X a K := CartesianMonoidalCategory.lift (e.symm s.val) (𝟙 _)
  have w : verticalParameterHomEquiv K E (k ≫ unc φ) =
      verticalParameterHomEquiv K _ k ≫ (unc φ).app (op ⦋0⦌) :=
    verticallyDiscreteAdjRowZero.homEquiv_naturality_right
      (horizontalColumnFunctors.flip.map k) (horizontalColumnFunctors.flip.map (unc φ))
  change verticalParameterHomEquiv K E (k ≫ unc φ) = _
  rw [w]
  congr 1
  change CartesianMonoidalCategory.lift ((e.symm s.val).app (op ⦋0⦌)) (𝟙 K) = pair 0 s.val
  rw [h]
  rfl

/-- Consume the same φ and moving argument s as QFH, now in horizontal
degree one. The over-base commuting square comes from φ, not a uniqueness
or an assumed transport operation. -/
def dependentEdge {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    {K : SSet.{u}} (z : K ⟶ QFH.row X 0) (φ : Fam p a K) (s : QFH.Sections X a K z) :
    K ⟶ QFH.row E 1 :=
  pair 1 (s.val ≫ QFK.contraction X a) ≫ (unc φ).app (op ⦋1⦌)

theorem over {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (z : K ⟶ QFH.row X 0) (φ : Fam p a K) (s : QFH.Sections X a K z) :
    dependentEdge p a z φ s ≫ p.app (op ⦋1⦌) = (QFH.sectionEquiv X a K z s).val := by
  let F := verticalSliceMappingSpaceHomEquiv p (QFH.π X a) K φ
  have h := NatTrans.congr_app F.property (op ⦋1⦌)
  change F.val.app (op ⦋1⦌) ≫ _ = _ ≫ _ at h
  change (pair 1 _ ≫ F.val.app _) ≫ _ = s.val ≫ QFH.forgetJoin X a 0
  rw [Category.assoc,h,← Category.assoc]
  change (CartesianMonoidalCategory.lift _ (𝟙 K) ≫ CartesianMonoidalCategory.fst _ _) ≫ _ = _
  rw [CartesianMonoidalCategory.lift_fst,Category.assoc,contraction_projection]

theorem faces {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (z : K ⟶ QFH.row X 0) (φ : Fam p a K) (s : QFH.Sections X a K z) (i : Fin 2) :
    dependentEdge p a z φ s ≫ E.δ i =
      pair 0 (s.val ≫ QFK.contraction X a ≫ (QFH.rep X a).δ i) ≫ (unc φ).app (op ⦋0⦌) := by
  have h := (unc φ).naturality (SimplexCategory.δ i).op
  change (QFK.P X a K).δ i ≫ _ = _ ≫ E.δ i at h
  unfold dependentEdge
  rw [Category.assoc,← h,← Category.assoc,pair_face,Category.assoc]

theorem literal {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (z : K ⟶ QFH.row X 0) (φ : Fam p a K) (l m : Nat) (g : QFF.Realize (QFH.env l a z) (QFF.sourceHom l)) :
    let s := QFH.domainEquiv l a z g
    let u := dependentEdge p a z φ s
    u ≫ E.δ 1 = QFG.output p a K φ (QFG.bodySpine l m) ∧
    u ≫ E.δ 0 = ((QFH.beforeEquiv p l m a z) (QFH.interpretedArrow p l m a z φ g)).val ∧
    u ≫ p.app (op ⦋1⦌) = (QFH.sectionEquiv X a K z s).val := by
  intro s u
  refine ⟨?_,?_,over p a z φ s⟩
  · rw [← QFH.idApplication p a K φ l m,eval_row]
    change dependentEdge p a z φ s ≫ E.δ 1 = _
    rw [faces,QFK.source,QFK.id_pre]
  · unfold QFH.interpretedArrow
    rw [Equiv.apply_symm_apply,eval_row]
    change dependentEdge p a z φ s ≫ E.δ 0 = _
    rw [faces,QFK.target,Category.comp_id]

#print axioms contraction_projection
#print axioms eval_row
#print axioms over
#print axioms faces
#print axioms literal
end
end QFL
