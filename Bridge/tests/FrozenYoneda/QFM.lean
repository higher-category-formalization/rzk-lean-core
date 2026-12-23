import QFL
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFM
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev initial (X : BisimplicialSet.{u}) (n : SimplexCategory) :=
  X.map (SimplexCategory.const ⦋0⦌ n 0).op
/-- Horizontal uniqueness only: comparison with the base simplex and first
lifted object is mono in every degree. This is *not* inferred from the
homotopical notion of Reedy left fibration. -/
def Separated {X E : BisimplicialSet.{u}} (p : E ⟶ X) : Prop :=
  ∀ (n : SimplexCategory) {K : SSet.{u}} (s t : K ⟶ E.obj (op n)),
    s ≫ p.app (op n) = t ≫ p.app (op n) → s ≫ initial E n = t ≫ initial E n → s = t

theorem initial_one (E : BisimplicialSet.{u}) : initial E ⦋1⦌ = E.δ (1 : Fin 2) :=
  QFH.start_eq E

theorem identityLift {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    {K : SSet.{u}} (φ : QFL.Fam p a K) :
    (QFK.inc X a K).app (op ⦋0⦌) ≫ (QFL.unc φ).app (op ⦋0⦌) =
    (φ ≫ covariantYonedaEvaluation p a) ≫ pullback.fst _ _ := by
  rw [← QFG.output_eq p a K φ (QFG.bodySpine 0 0),← QFH.idApplication p a K φ 0 0,QFL.eval_row]
  rw [QFK.inc_row]
  rfl

theorem edge_source {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    {K : SSet.{u}} (z : K ⟶ QFH.row X 0) (φ : QFL.Fam p a K) (s : QFH.Sections X a K z) :
    QFL.dependentEdge p a z φ s ≫ initial E ⦋1⦌ =
      (φ ≫ covariantYonedaEvaluation p a) ≫ pullback.fst _ _ := by
  rw [initial_one,QFL.faces,QFK.source,QFK.id_pre,← identityLift,QFK.inc_row]
  rfl

/-- Reindex a vertical family along an arbitrary test arrow. The row-level
proof below needs this for the test A₀ × K → K; diagonal testing only at K
does not see the universal object-and-parameter pair. -/
def vreindex {K L : SSet.{u}} (r : L ⟶ K) : verticalParameter L ⟶ verticalParameter K where
  app _ := r
  naturality _ _ _ := by change 𝟙 _ ≫ r = r ≫ 𝟙 _; simp
def repTest (X : BisimplicialSet.{u}) (a : Vertex X) {K L : SSet.{u}} (r : L ⟶ K) :
    QFK.P X a L ⟶ QFK.P X a K :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
    (CartesianMonoidalCategory.snd _ _ ≫ vreindex r)

abbrev xf (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) :=
  CartesianMonoidalCategory.fst (QFH.rep X a) (verticalParameter K) ≫ QFH.π X a
noncomputable def reFamily {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    {K L : SSet.{u}} (r : L ⟶ K) (φ : QFL.Fam p a K) : QFL.Fam p a L :=
  (verticalSliceMappingSpaceHomEquiv _ _ _).symm ⟨repTest X a r ≫ QFL.unc φ,by
    rw [Category.assoc,(verticalSliceMappingSpaceHomEquiv _ _ _ φ).property]
    change _ ≫ _ ≫ _ = _
    rw [← Category.assoc]
    simp [repTest]⟩
theorem re_unc {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    {K L : SSet.{u}} (r : L ⟶ K) (φ : QFL.Fam p a K) :
    QFL.unc (reFamily p a r φ) = repTest X a r ≫ QFL.unc φ := by
  unfold reFamily QFL.unc
  rw [Equiv.apply_symm_apply]
theorem commute_id (X : BisimplicialSet.{u}) (a : Vertex X) {K L : SSet.{u}} (r : L ⟶ K) :
    QFK.inc X a L ≫ repTest X a r = vreindex r ≫ QFK.inc X a K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [QFK.inc,repTest,← Category.assoc,vertexObjectIsTerminal.hom_ext
      (vreindex r ≫ vertexObjectIsTerminal.from _) (vertexObjectIsTerminal.from _)]
  · simp [QFK.inc,repTest]

theorem eval_reparam {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    {K L : SSet.{u}} (r : L ⟶ K) (φ : QFL.Fam p a K) :
    (reFamily p a r φ ≫ covariantYonedaEvaluation p a) ≫ pullback.fst _ _ =
        r ≫ (φ ≫ covariantYonedaEvaluation p a) ≫ pullback.fst _ _ := by
  rw [← identityLift,← identityLift,re_unc]
  change (QFK.inc X a L).app _ ≫ (repTest X a r).app _ ≫ _ = _
  rw [← Category.assoc,← NatTrans.comp_app,commute_id,NatTrans.comp_app,Category.assoc]
  rfl

theorem test_row {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    {K L : SSet.{u}} (r : L ⟶ K) (φ : QFL.Fam p a K) (s : L ⟶ QFH.row (QFH.rep X a) 0) :
    (QFH.applyAt p a (s ≫ (QFH.π X a).app _) (reFamily p a r φ) ⟨s,rfl⟩).val =
      CartesianMonoidalCategory.lift s r ≫ (QFL.unc φ).app (op ⦋0⦌) := by
  rw [QFL.eval_row,re_unc,NatTrans.comp_app,← Category.assoc]
  congr 1

theorem row_faithful {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Separated p) (a : Vertex X)
    (K : SSet.{u}) (φ ψ : QFL.Fam p a K)
    (h : φ ≫ covariantYonedaEvaluation p a = ψ ≫ covariantYonedaEvaluation p a) :
    (QFL.unc φ).app (op ⦋0⦌) = (QFL.unc ψ).app (op ⦋0⦌) := by
  let V := QFH.row (QFH.rep X a) 0
  let r := CartesianMonoidalCategory.snd V K
  let s := CartesianMonoidalCategory.fst V K
  let z := s ≫ (QFH.π X a).app (op ⦋0⦌)
  let g : QFH.Sections X a (V ⊗ K) z := ⟨s,rfl⟩
  let φ' := reFamily p a r φ
  let ψ' := reFamily p a r ψ
  have edge : QFL.dependentEdge p a z φ' g = QFL.dependentEdge p a z ψ' g := by
    apply hp ⦋1⦌
    · rw [QFL.over,QFL.over]
    · rw [edge_source,edge_source,eval_reparam,eval_reparam,h]
  have ev := congrArg (fun l => l ≫ E.δ (0 : Fin 2)) edge
  change QFL.dependentEdge p a z φ' g ≫ E.δ 0 = QFL.dependentEdge p a z ψ' g ≫ E.δ 0 at ev
  rw [QFL.faces,QFL.faces,QFK.target,Category.comp_id] at ev
  have w (η : QFL.Fam p a K) : QFL.pair 0 g.val ≫ (QFL.unc (reFamily p a r η)).app _ = (QFL.unc η).app (op ⦋0⦌) := by
    have j := test_row p a r η s
    rw [QFL.eval_row] at j
    change _ = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst V K)
      (CartesianMonoidalCategory.snd V K) ≫ _ at j
    simpa only [CartesianMonoidalCategory.lift_fst_snd,Category.id_comp] using j
  exact (w φ).symm.trans (ev.trans (w ψ))

theorem faithful {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Separated p)
    (a : Vertex X) (K : SSet.{u}) (φ ψ : QFL.Fam p a K)
    (h : φ ≫ covariantYonedaEvaluation p a = ψ ≫ covariantYonedaEvaluation p a) : φ = ψ := by
  apply (verticalSliceMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  apply NatTrans.ext; funext n
  apply hp n.unop
  · exact (NatTrans.congr_app (verticalSliceMappingSpaceHomEquiv _ _ _ φ).property n).trans
      (NatTrans.congr_app (verticalSliceMappingSpaceHomEquiv _ _ _ ψ).property n).symm
  · have x (η : QFL.Fam p a K) :
      (QFL.unc η).app n ≫ initial E n.unop = initial (QFK.P X a K) n.unop ≫ (QFL.unc η).app (op ⦋0⦌) :=
      ((QFL.unc η).naturality _).symm
    change (QFL.unc φ).app n ≫ initial E n.unop = (QFL.unc ψ).app n ≫ initial E n.unop
    rw [x,x,row_faithful p hp a K φ ψ h]

/-- The hypothesis is supplied by the ordinary strict pullback condition
on each initial vertex, with no right lifting/contractibility conflation. -/
theorem separated_of_pullback {X E : BisimplicialSet.{u}} (p : E ⟶ X)
    (hp : ∀ n, IsPullback (p.app (op n)) (initial E n) (initial X n) (p.app (op ⦋0⦌))) :
    Separated p := fun n _ _ _ h₁ h₂ => (hp n).hom_ext h₁ h₂

theorem evaluation_mono {X E : BisimplicialSet.{u}} (p : E ⟶ X) (hp : Separated p) (a : Vertex X) :
    Mono (covariantYonedaEvaluation p a) := ⟨fun φ ψ h => faithful p hp a _ φ ψ h⟩

#print axioms identityLift
#print axioms edge_source
#print axioms re_unc
#print axioms eval_reparam
#print axioms test_row
#print axioms row_faithful
#print axioms faithful
#print axioms evaluation_mono
end
end QFM
