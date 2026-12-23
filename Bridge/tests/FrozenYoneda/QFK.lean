import QFJ
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open AugmentedSimplexCategory
namespace QFK
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable section
/-- Cofaces of the free simplex have their index shifted by the prefixed vertex.
The public ordinal formula gives the join identity without assuming a
horizontal compatibility for the representable chart. -/
theorem joinFace {n : ℕ} (j : Fin (n+2)) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ j) ≫
      (prefixPointJoinStdIso (n+1)).hom = (prefixPointJoinStdIso n).hom ≫ SSet.stdSimplex.δ j.succ := by
  have h : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ j) ≫
       (simplicialJoinStdIso 0 (n+1)).hom = (simplicialJoinStdIso 0 n).hom ≫
       SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ j)) := by
    have hi : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 Δ[0] := SSet.stdSimplex.map_id ⦋0⦌
    rw [← hi]
    exact simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ j)
  simp only [prefixPointJoinStdIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, h]
  simp only [Category.assoc, ← Functor.map_comp, CosimplicialObject.δ, tensorHomOf_point_delta]

theorem chartFace (X : BisimplicialSet.{u}) (a : Vertex X) {n : Nat} (j : Fin (n+2)) :
    (QFH.rep X a).δ j ≫ QFH.forgetJoin X a n = QFH.forgetJoin X a (n+1) ≫ X.δ j.succ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
  let C := horizontalColumn X d
  let z : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[n+1] ⟶ (pointedColumns X a).obj d := s
  let m := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ j)
  let e := prefixPointJoinStdIso.{u} n
  let e' := prefixPointJoinStdIso.{u} (n+1)
  have he : e.inv ≫ m = SSet.stdSimplex.δ j.succ ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc,joinFace,← Category.assoc,Iso.inv_hom_id,Category.id_comp,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  change SSet.yonedaEquiv (X := C) (e.inv ≫ m ≫ z.right) =
    C.map (SimplexCategory.δ j.succ).op (SSet.yonedaEquiv (X := C) (e'.inv ≫ z.right))
  rw [SSet.yonedaEquiv_naturality,← Category.assoc,he,Category.assoc]
  rfl

/-- Every tested object in the actual fixed-source join has a canonical edge
from the actual identity: duplicate the fixed source of its original arrow. -/
def contraction (X : BisimplicialSet.{u}) (a : Vertex X) :
    QFH.row (QFH.rep X a) 0 ⟶ QFH.row (QFH.rep X a) 1 :=
  QFH.rebuild X a 1 _ (QFH.forgetJoin X a 0 ≫ X.σ (0 : Fin 2)) (by
    have h : X.σ (0 : Fin 2) ≫ QFH.start X 1 = QFH.start X 0 := by
      change X.map _ ≫ X.map _ = X.map _
      rw [← X.map_comp]
      congr 1
    rw [Category.assoc,h,QFH.forget_start])

theorem target (X : BisimplicialSet.{u}) (a : Vertex X) :
    contraction X a ≫ (QFH.rep X a).δ (0 : Fin 2) = 𝟙 _ := by
  apply QFH.cancel_forget X a 0
  rw [Category.assoc,chartFace,← Category.assoc]
  change (QFH.rebuild X a 1 _ _ _ ≫ QFH.forgetJoin X a 1) ≫ _ = _
  rw [QFH.rebuild_forget, Category.assoc,Category.id_comp]
  change QFH.forgetJoin X a 0 ≫ (X.σ (0 : Fin 2) ≫ X.δ (1 : Fin 3)) = _
  rw [SimplicialObject.δ_comp_σ_succ' X (by decide : (1 : Fin 3) = (0 : Fin 2).succ),Category.comp_id]

theorem source (X : BisimplicialSet.{u}) (a : Vertex X) :
    contraction X a ≫ (QFH.rep X a).δ (1 : Fin 2) = (QFH.idSection a _).val := by
  apply QFH.cancel_forget X a 0
  rw [Category.assoc,chartFace,← Category.assoc]
  change (QFH.rebuild X a 1 _ _ _ ≫ QFH.forgetJoin X a 1) ≫ _ = _
  rw [QFH.rebuild_forget, Category.assoc]
  have h : X.σ (0 : Fin 2) ≫ X.δ (2 : Fin 3) = QFH.start X 0 ≫ X.σ 0 := by
    change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
    rw [← X.map_comp,← X.map_comp]
    congr 1
    apply congrArg Quiver.Hom.op
    apply SimplexCategory.Hom.ext
    ext j; fin_cases j <;> rfl
  change _ ≫ (X.σ (0 : Fin 2) ≫ X.δ (2 : Fin 3)) = _
  rw [h,← Category.assoc,QFH.forget_start]
  exact (QFH.idSection_edge a _).symm

/-- As maps of vertical simplicial sets, the constant-domain row of the
identity section stays constant under reindexing by an arbitrary test. -/
theorem id_pre (X : BisimplicialSet.{u}) (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L) :
    r ≫ (QFH.idSection a L).val = (QFH.idSection a K).val := by
  apply QFH.cancel_forget X a 0
  rw [Category.assoc]
  have h (J : SSet.{u}) : (QFH.idSection a J).val ≫ QFH.forgetJoin X a 0 =
      SSet.const a ≫ X.σ 0 := QFH.idSection_edge a J
  rw [h,h,← Category.assoc,SSet.comp_const]

abbrev P (X : BisimplicialSet.{u}) (a : Vertex X) (T : SSet.{u}) :=
  QFH.rep X a ⊗ verticalParameter T
abbrev C (B : SSet.{u}) := (Functor.const SimplexCategoryᵒᵖ).obj B
/-- Include the actual identity in the representable while retaining the
arbitrary entire coefficient parameter; no terminal-parameter assumption. -/
def inc (X : BisimplicialSet.{u}) (a : Vertex X) (T : SSet.{u}) : verticalParameter T ⟶ P X a T :=
  CartesianMonoidalCategory.lift
    (vertexObjectIsTerminal.from _ ≫ covariantRepresentableIdentityMap X a) (𝟙 _)
abbrev forget (X : BisimplicialSet.{u}) (a : Vertex X) (T : SSet.{u}) :
    P X a T ⟶ verticalParameter T := CartesianMonoidalCategory.snd _ _

theorem inc_row (X : BisimplicialSet.{u}) (a : Vertex X) (T : SSet.{u}) :
    (inc X a T).app (op ⦋0⦌) = CartesianMonoidalCategory.lift (QFH.idSection a T).val (𝟙 T) := by
  rfl

theorem onlyLabel (X : BisimplicialSet.{u}) (a : Vertex X) (T B : SSet.{u})
    (G : P X a T ⟶ C B) : forget X a T ≫ inc X a T ≫ G = G := by
  let A := QFH.rep X a
  let V := QFH.row A 0
  let U := V ⊗ T
  let θ : U ⟶ QFH.row (P X a T) 1 :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst V T ≫ contraction X a)
      (CartesianMonoidalCategory.snd V T)
  have ct (j : Fin 2) :
      θ ≫ (P X a T).δ j = CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst V T ≫ contraction X a ≫ A.δ j) (CartesianMonoidalCategory.snd V T) := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro k; rfl
  have e (j : Fin 2) : (((P X a T).δ j) ≫ G.app (op ⦋0⦌)) = G.app (op ⦋1⦌) := by
    have w := G.naturality (SimplexCategory.δ j).op
    change (P X a T).δ j ≫ G.app (op ⦋0⦌) = G.app (op ⦋1⦌) ≫ 𝟙 _ at w
    simpa using w
  have eq := congrArg (fun f => θ ≫ f) ((e 1).trans (e 0).symm)
  change θ ≫ (P X a T).δ 1 ≫ _ = θ ≫ (P X a T).δ 0 ≫ _ at eq
  rw [← Category.assoc θ ((P X a T).δ 1),← Category.assoc θ ((P X a T).δ 0), ct 1,ct 0] at eq
  rw [source,target,Category.comp_id,id_pre,CartesianMonoidalCategory.lift_fst_snd,Category.id_comp] at eq
  have at0 : (forget X a T ≫ inc X a T ≫ G).app (op ⦋0⦌) = G.app (op ⦋0⦌) := by
    change CartesianMonoidalCategory.snd V T ≫ (inc X a T).app _ ≫ G.app _ = _
    rw [inc_row,← Category.assoc,CartesianMonoidalCategory.comp_lift,id_pre,Category.comp_id]
    exact eq
  apply NatTrans.ext; funext n
  let α : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  have d (F : P X a T ⟶ C B) : (P X a T).map α ≫ F.app (op ⦋0⦌) = F.app n := by
    have w := F.naturality α
    change _ = F.app n ≫ 𝟙 _ at w
    simpa using w
  rw [← d (forget X a T ≫ inc X a T ≫ G),at0,d]

/-- On *all* bisimplicial transformations with a constant-horizontal
coefficient the preceding calculation gives a strict parameterwise inverse. -/
def labels (X : BisimplicialSet.{u}) (a : Vertex X) (T B : SSet.{u}) :
    (P X a T ⟶ C B) ≃ (verticalParameter T ⟶ C B) where
  toFun G := inc X a T ≫ G
  invFun f := forget X a T ≫ f
  left_inv := onlyLabel X a T B
  right_inv f := by change inc X a T ≫ forget X a T ≫ f = f; simp [inc,forget]

abbrev projection (X : BisimplicialSet.{u}) (B : SSet.{u}) :=
  CartesianMonoidalCategory.fst X (C B)
abbrev label (X : BisimplicialSet.{u}) (B : SSet.{u}) :=
  CartesianMonoidalCategory.snd X (C B)
/-- A map over X into X × C(B) is exactly its label component. -/
def sliceLabels (X : BisimplicialSet.{u}) (a : Vertex X) (T B : SSet.{u}) :
    {g : P X a T ⟶ X ⊗ C B //
      g ≫ projection X B = CartesianMonoidalCategory.fst _ _ ≫ QFH.π X a} ≃ (P X a T ⟶ C B) where
  toFun g := g.val ≫ label X B
  invFun l := ⟨CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _ ≫ QFH.π X a) l,
    CartesianMonoidalCategory.lift_fst _ _⟩
  left_inv g := by apply Subtype.ext; apply CartesianMonoidalCategory.hom_ext <;> simp [projection,label,g.property.symm]
  right_inv _ := CartesianMonoidalCategory.lift_snd _ _
def sourceEquiv (X : BisimplicialSet.{u}) (a : Vertex X) (T B : SSet.{u}) :
    (T ⟶ verticalSliceMappingSpace (projection X B) (QFH.π X a)) ≃ (T ⟶ B) :=
  (verticalSliceMappingSpaceHomEquiv _ _ T).trans ((sliceLabels X a T B).trans
    ((labels X a T B).trans (verticalParameterHomEquiv T (C B))))
abbrev fiber (X : BisimplicialSet.{u}) (a : Vertex X) (B : SSet.{u}) :=
  pullback ((projection X B).app (op ⦋0⦌)) (SSet.const (X := (Δ[0] : SSet.{u})) a)
def fiberEquiv (X : BisimplicialSet.{u}) (a : Vertex X) (T B : SSet.{u}) :
    (T ⟶ fiber X a B) ≃ (T ⟶ B) where
  toFun y := y ≫ pullback.fst _ _ ≫ (label X B).app (op ⦋0⦌)
  invFun l := pullback.lift (CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from T ≫ SSet.const a) l)
      (SSet.stdSimplex.isTerminalObj₀.from T) (CartesianMonoidalCategory.lift_fst _ _)
  left_inv y := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]
        change _ = (y ≫ pullback.fst _ _) ≫ (projection X B).app (op ⦋0⦌)
        rw [Category.assoc,pullback.condition,← Category.assoc]
        congr 1
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [CartesianMonoidalCategory.lift_snd,Category.assoc]
        rfl
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv l := by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc]
    exact CartesianMonoidalCategory.lift_snd _ _

/-- The map whose inverse was constructed is the stock covariant Yoneda
evaluation, not another equivalence of the same source and target. -/
theorem actual (X : BisimplicialSet.{u}) (a : Vertex X) (T B : SSet.{u})
    (φ : T ⟶ verticalSliceMappingSpace (projection X B) (QFH.π X a)) :
    fiberEquiv X a T B (φ ≫ covariantYonedaEvaluation (projection X B) a) = sourceEquiv X a T B φ := by
  let F := (verticalSliceMappingSpaceHomEquiv (projection X B) (QFH.π X a) T φ).val
  change (φ ≫ covariantYonedaEvaluation (projection X B) a) ≫ pullback.fst _ _ ≫ _ =
    verticalParameterHomEquiv T (C B) (inc X a T ≫ F ≫ label X B)
  rw [← Category.assoc,← QFG.output_eq (projection X B) a T φ (QFG.bodySpine 0 0)]
  change verticalParameterHomEquiv T _ (CartesianMonoidalCategory.lift
    (vertexObjectIsTerminal.from _ ≫ (vertexMapEquiv _).symm (QFG.joined a 0 _ _)) (𝟙 _) ≫ F) ≫ _ = _
  rw [QFG.joined_eq,← Category.assoc (inc X a T) F]
  exact (verticallyDiscreteAdjRowZero.homEquiv_naturality_right
    (horizontalColumnFunctors.flip.map (inc X a T ≫ F)) (horizontalColumnFunctors.flip.map (label X B))).symm

theorem evaluation_iso (X : BisimplicialSet.{u}) (a : Vertex X) (B : SSet.{u}) :
    IsIso (covariantYonedaEvaluation (projection X B) a) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := (sourceEquiv X a T B).trans (fiberEquiv X a T B).symm
  have h (φ) : φ ≫ covariantYonedaEvaluation (projection X B) a = e φ := by
    apply (fiberEquiv X a T B).injective
    rw [actual]
    exact ((fiberEquiv X a T B).apply_symm_apply _).symm
  exact (funext h) ▸ e.bijective

#print axioms chartFace
#print axioms contraction
#print axioms source
#print axioms target
#print axioms onlyLabel
#print axioms labels
#print axioms sourceEquiv
#print axioms fiberEquiv
#print axioms actual
#print axioms evaluation_iso
end
end QFK
