import NativeYonedaFatFibration
import NativeYonedaFatEvaluation
import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestrictionBaseChange
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-! The actual ordered-arrow object H_a over X is a Reedy left fibration.
This is not inferred from row equivalences alone: its matching fibrations
come from the endpoint cotensor square, and the zero-row comparison is an
isomorphism, identifying the relative initial-vertex targets. -/
open CategoryTheory Limits Opposite HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen
namespace NativeYoneda.Pointed.FatFibration
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
theorem comparisonSquare (X : BisimplicialSet.{u}) (a : Vertex X) :
    CommSq (compare X a) (covariantRepresentableProjection X a) (fatProjection X a) (𝟙 X) :=
  ⟨(compare_over X a).trans (Category.comp_id _).symm⟩

theorem weighted_zero (X : BisimplicialSet.{u}) (a : Vertex X) :
    IsIso (horizontalWeightedLimitMap (compare X a) Δ[0]) := by
  let : IsIso ((compare X a).app (op ⦋0⦌)) := vertical_zero_iso X a
  let e := horizontalWeightedLimitStdSimplex (fatRepresentable X a) 0
  have : IsIso (horizontalWeightedLimitMap (compare X a) Δ[0] ≫ e.hom) := by
    dsimp only [e]; rw [horizontalWeightedLimitStdSimplex_natural]; infer_instance
  exact IsIso.of_isIso_comp_right _ e.hom

theorem target_iso (X : BisimplicialSet.{u}) (a : Vertex X) (n : ℕ) :
    IsIso (relativeHorizontalRestrictionTargetMap (comparisonSquare X a) (horizontalInitialVertex n)) := by
  let : IsIso (horizontalWeightedLimitMap (compare X a) Δ[0]) := weighted_zero X a
  let (k : ℕ) : IsIso (horizontalWeightedLimitMap (𝟙 X) Δ[k]) :=
    inferInstanceAs (IsIso ((horizontalWeightedLimitFunctor Δ[k]).map (𝟙 X)))
  unfold relativeHorizontalRestrictionTargetMap
  infer_instance

theorem relativeTarget_kan {E B : BisimplicialSet.{u}} {p : E ⟶ B} (hp : IsReedyFibration p)
    (hB : IsReedyFibrant B) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    (relativeHorizontalRestrictionTarget p i).KanComplex := by
  let t := terminal.from B
  let ht := terminalIsTerminal (C := BisimplicialSet.{u})
  have hf : IsReedyFibration t := (isReedyFibration_iff_isReedyFibrant_of_isTerminal ht t).2 hB
  have hE : IsReedyFibrant E :=
    (isReedyFibration_iff_isReedyFibrant_of_isTerminal ht (p ≫ t)).1 (isReedyFibration_comp hp hf)
  let : (horizontalWeightedLimit E K).KanComplex := weightedLimit_kan hE _
  let : Fibration (pullback.fst (horizontalWeightedLimitMap p K) (horizontalRestriction B i)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.rlp.of_isPullback
      (IsPullback.of_hasPullback _ _).flip ((SSet.modelCategoryQuillen.fibration_iff _).1
        (horizontalRestriction_fibration_of_isReedyFibrant hB i)))
  exact isFibrant_of_fibration (pullback.fst (horizontalWeightedLimitMap p K) (horizontalRestriction B i))

theorem left {X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X) (a : Vertex X) :
    IsReedyLeftFibration (fatProjection X a) := by
  have hr := reedy hX.1.1 a
  refine ⟨hr,?_⟩
  intro n
  let i := horizontalInitialVertex.{u} n
  let c := compare X a
  let h := fatProjection X a
  let s := comparisonSquare X a
  let : Mono i := ⟨fun f g _ => SSet.stdSimplex.isTerminalObj₀.hom_ext f g⟩
  let : Fibration (relativeHorizontalRestriction h i) := (isReedyFibration_iff_relativeHorizontalRestriction_mono h).1 hr i
  let : (relativeHorizontalRestrictionTarget h i).KanComplex := relativeTarget_kan hr hX.1.1 i
  have eh : SSet.categoricalEquivalences (horizontalWeightedLimitMap c Δ[n]) := by
    let e : Arrow.mk (horizontalWeightedLimitMap c Δ[n]) ≅ Arrow.mk (c.app (op ⦋n⦌)) :=
      Arrow.isoMk (horizontalWeightedLimitStdSimplex _ n) (horizontalWeightedLimitStdSimplex _ n)
        (horizontalWeightedLimitStdSimplex_natural c n).symm
    exact (SSet.categoricalEquivalences.arrow_mk_iso_iff e).2 (vertical_rows_categorical hX a n)
  have ht : IsIso (relativeHorizontalRestrictionTargetMap s i) := target_iso X a n
  rw [← SSet.categoricalFibrations_inf_categoricalEquivalences]
  refine ⟨categorical_of_kan_fibration (relativeHorizontalRestriction h i),?_⟩
  apply SSet.categoricalEquivalences.of_precomp (horizontalWeightedLimitMap c Δ[n]) _ eh
  rw [relativeHorizontalRestriction_natural s i]
  exact SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalence_of_rlp_monomorphisms ((isReedyLeftFibration_covariantRepresentableProjection hX.1 a).2 n))
    (SSet.categoricalEquivalences.of_isIso _)

/-- The coefficients may themselves be bona-fide geometric covariant
representables, including vertical higher simplices, in the stated order. -/
theorem representableEvaluation {X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X) (a b : Vertex X) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fatEvaluation (fatProjection X b) a) :=
  fatEvaluation_rlp hX _ (left hX b) a
end
end NativeYoneda.Pointed.FatFibration
#print axioms NativeYoneda.Pointed.FatFibration.target_iso
#print axioms NativeYoneda.Pointed.FatFibration.left
#print axioms NativeYoneda.Pointed.FatFibration.representableEvaluation
