import NativeYonedaReedy
import NativeYonedaInverse
open CategoryTheory Functor Limits Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
private theorem parameterPost {T U : BisimplicialSet.{u}} {K : SSet.{u}} (g : verticalParameter K ⟶ T) (f : T ⟶ U) :
    verticalParameterHomEquiv K U (g ≫ f) = verticalParameterHomEquiv K T g ≫ f.app (op ⦋0⦌) :=
  verticallyDiscreteAdjRowZero.homEquiv_naturality_right (horizontalColumnFunctors.flip.map g) (horizontalColumnFunctors.flip.map f)


private theorem parameterPre {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (q : A ⟶ X)
    {K L : SSet.{u}} (r : K ⟶ L) (φ : L ⟶ verticalSliceMappingSpace p q) :
    ((verticalSliceMappingSpaceHomEquiv p q K) (r ≫ φ)).val =
      (A ◁ QFM.vreindex r) ≫ ((verticalSliceMappingSpaceHomEquiv p q L) φ).val := by
  let Z := (ihom A).obj E
  let f := φ ≫ pullback.fst _ _
  let g := (verticalParameterHomEquiv L Z).symm f
  have nat : (verticalParameterHomEquiv K Z).symm (r ≫ f) = QFM.vreindex r ≫ g := by
    apply (verticalParameterHomEquiv K Z).injective
    rw [Equiv.apply_symm_apply]
    change r ≫ f = r ≫ g.app (op ⦋0⦌)
    rw [show g.app (op ⦋0⦌) = f from (verticalParameterHomEquiv L Z).apply_symm_apply f]
  change uncurry ((verticalParameterHomEquiv K Z).symm ((r ≫ φ) ≫ pullback.fst _ _)) = _ ≫ uncurry g
  rw [Category.assoc]; change uncurry ((verticalParameterHomEquiv K Z).symm (r ≫ f)) = _
  rw [nat,uncurry_natural_left]


theorem restrict_comp {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (φ : K ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    φ ≫ restrictMap p a = restrictAt p a φ := by
  simpa only [Category.comp_id,restrictMap] using (restrictAt_natural p a φ (𝟙 _)).symm

theorem restrict_rlp {E X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X)
    (p : E ⟶ X) (hp : IsReedyFibration p) (a : Vertex X) :
    (monomorphisms SSet.{u}).rlp (restrictMap p a) := by
  intro K L j hj
  let : Mono j := hj
  constructor; intro h k sq
  let D := covariantRepresentable X a
  let H := fatRepresentable X a
  let c := compare X a
  let π := fatProjection X a
  let π' := covariantRepresentableProjection X a
  let j' := QFM.vreindex j
  let l := (verticalSliceMappingSpaceHomEquiv p π K) h
  let r := (verticalSliceMappingSpaceHomEquiv p π' L) k
  have agree : (c ▷ verticalParameter K) ≫ l.val = (D ◁ j') ≫ r.val := by
    have e := congrArg (fun ψ => ((verticalSliceMappingSpaceHomEquiv p π' K) ψ).val) sq.w
    rw [restrict_comp, parameterPre] at e
    exact (restrictAt_read p a h).symm.trans e
  let s := PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) c j'
  let z := s.isPushout.desc l.val r.val agree
  let b := fst H (verticalParameter L) ≫ π
  have z_left : s.inl ≫ z = l.val := s.isPushout.inl_desc _ _ _
  have z_right : s.inr ≫ z = r.val := s.isPushout.inr_desc _ _ _
  have over : CommSq z s.ι p b := by
    constructor
    apply s.hom_ext
    · rw [← Category.assoc, z_left, l.property, ← Category.assoc, s.inl_ι]
      change _ = (H ◁ j') ≫ fst H (verticalParameter L) ≫ π
      rw [← Category.assoc, whiskerLeft_fst]
    · rw [← Category.assoc, z_right, r.property, ← Category.assoc, s.inr_ι]
      change _ = (c ▷ verticalParameter L) ≫ fst H (verticalParameter L) ≫ π
      rw [← Category.assoc, whiskerRight_fst, Category.assoc, compare_over]
  let : HasLiftingProperty s.ι p := compare_pushout_lifts hX a j s hp hX.1.1
  let sol := (verticalSliceMappingSpaceHomEquiv p π L).symm ⟨over.lift,over.fac_right⟩
  refine ⟨⟨sol, ?_, ?_⟩⟩
  · apply (verticalSliceMappingSpaceHomEquiv p π K).injective; apply Subtype.ext
    rw [parameterPre]
    change (H ◁ j') ≫ ((verticalSliceMappingSpaceHomEquiv p π L) ((verticalSliceMappingSpaceHomEquiv p π L).symm _)).val = l.val
    rw [Equiv.apply_symm_apply]
    change (H ◁ j') ≫ over.lift = l.val
    calc
      _ = (s.inl ≫ s.ι) ≫ over.lift := by rw [s.inl_ι]; rfl
      _ = _ := by rw [Category.assoc,over.fac_left,z_left]
  · rw [restrict_comp]
    apply (verticalSliceMappingSpaceHomEquiv p π' L).injective; apply Subtype.ext
    change QFL.unc (p:=p) (a:=a) (restrictAt p a sol) = r.val
    rw [restrictAt_read]
    change (c ▷ verticalParameter L) ≫ ((verticalSliceMappingSpaceHomEquiv p π L) ((verticalSliceMappingSpaceHomEquiv p π L).symm _)).val = r.val
    rw [Equiv.apply_symm_apply]
    change (c ▷ verticalParameter L) ≫ over.lift = r.val
    calc
      _ = (s.inr ≫ s.ι) ≫ over.lift := by rw [s.inr_ι]; rfl
      _ = _ := by rw [Category.assoc,over.fac_left,z_right]

theorem fatEvaluation_rlp {E X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X)
    (p : E ⟶ X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    (monomorphisms SSet.{u}).rlp (fatEvaluation p a) := by
  rw [← evaluation_square]
  exact (monomorphisms SSet).rlp.comp_mem _ _ (restrict_rlp hX p hp.1 a) (evaluation_rlp p hp a)

/-- An actual coherent inverse for evaluation in the independently defined
fixed-source-arrow family, not just a weak equivalence of two abstract objects. -/
theorem fatEvaluation_coherent {E X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X)
    (p : E ⟶ X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    let e := fatEvaluation p a
    ∃ (s : _ ⟶ _) (H : _ ⊗ SSet.coherentIso.{u} ⟶ _), s ≫ e = 𝟙 _ ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = e ≫ s ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 _ ∧ H ≫ e = fst _ _ ≫ e :=
  SSet.exists_coherentSection_of_rlp_monomorphisms (fatEvaluation_rlp hX p hp a)

theorem fatEvaluation_spaces {E X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X)
    (p : E ⟶ X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    IsIso (toKanHomotopyCategory.map (fatEvaluation p a)) :=
  isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (SSet.categoricalEquivalence_of_rlp_monomorphisms (fatEvaluation_rlp hX p hp a))

theorem fatInverseChoices_rlp {E X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X)
    (p : E ⟶ X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    (monomorphisms SSet.{u}).rlp (terminal.from (sectionSpace (fatEvaluation p a) (𝟙 _))) :=
  NativeYoneda.strictLiftSpace_rlp _ (fatEvaluation_rlp hX p hp a) _
end
end NativeYoneda.Pointed
#print axioms NativeYoneda.Pointed.restrict_rlp
#print axioms NativeYoneda.Pointed.fatEvaluation_rlp
#print axioms NativeYoneda.Pointed.fatEvaluation_coherent
#print axioms NativeYoneda.Pointed.fatEvaluation_spaces
#print axioms NativeYoneda.Pointed.fatInverseChoices_rlp
