import NativeYonedaVerticalSM7
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
/-! The actual precomposition with the ordinary-to-fat representable comparison
is a Kan fibration for Reedy coefficients, trivial for Reedy-left coefficients.
Both statements concern an arbitrary base. -/
open CategoryTheory Limits Opposite Functor MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen
namespace NativeYoneda.Staged.RestrictAny
open Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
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



theorem fibration {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyFibration p) (a : Vertex X) :
    Fibration (restrictMap p a) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro K L j hj
  have ha : SSet.anodyneExtensions j := le_llp_rlp _ _ hj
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
  let : Mono c := mono_compare X a
  let : HasLiftingProperty s.ι p := VerticalSM7.lift c j ha p hp s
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

theorem rlp {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    (monomorphisms SSet.{u}).rlp (restrictMap p a) := by
  let : (V a p).KanComplex := kanComplex_covariantYonedaFiber hp.1 a
  let : Fibration (ev a p) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (evaluation_rlp p hp a))
  let : (U a p).KanComplex := isFibrant_of_fibration (ev a p)
  let : Fibration (c a p) := fibration p hp.1 a
  rw [← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨categorical_of_kan_fibration (c a p),categorical a p hp⟩
end
end NativeYoneda.Staged.RestrictAny
#print axioms NativeYoneda.Staged.RestrictAny.fibration
#print axioms NativeYoneda.Staged.RestrictAny.rlp
