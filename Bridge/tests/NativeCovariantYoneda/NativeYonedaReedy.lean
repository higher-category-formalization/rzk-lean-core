import NativeYonedaVerticalRows
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
open CategoryTheory Limits Opposite HomotopicalAlgebra Functor MonoidalCategory
open scoped MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen
namespace NativeYoneda.Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem weightedLimit_kan {Z : BisimplicialSet.{u}} (hZ : IsReedyFibrant Z) (K : SSet.{u}) :
    (horizontalWeightedLimit Z K).KanComplex := by
  let j := initialBoundaryZero.to K
  let : Mono j := by
    apply (NatTrans.mono_iff_mono_app _).2
    intro d; apply (mono_iff_injective _).2
    rintro ⟨x, hx⟩ y _
    change x ∈ (SSet.boundary 0).obj d at hx
    rw [SSet.boundary_zero] at hx
    exact False.elim hx
  exact (isFibrant_iff_of_isTerminal (horizontalRestriction Z j) (matchingObjectZeroTerminal Z)).2
    (horizontalRestriction_fibration_of_isReedyFibrant hZ j)

theorem relativeMatching_kan {E B : BisimplicialSet.{u}} {p : E ⟶ B} (hp : IsReedyFibration p)
    (hB : IsReedyFibrant B) (n : ℕ) : (relativeMatchingObject p n).KanComplex := by
  let t := terminal.from B
  let ht := terminalIsTerminal (C := BisimplicialSet.{u})
  have hf : IsReedyFibration t := (isReedyFibration_iff_isReedyFibrant_of_isTerminal ht t).2 hB
  have hE : IsReedyFibrant E :=
    (isReedyFibration_iff_isReedyFibrant_of_isTerminal ht (p ≫ t)).1 (isReedyFibration_comp hp hf)
  let : (matchingObject E n).KanComplex := weightedLimit_kan hE _
  let : Fibration (matchingMap B n) := hB n
  let : Fibration (pullback.fst (horizontalWeightedLimitMap p ∂Δ[n]) (matchingMap B n)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.rlp.of_isPullback
      (IsPullback.of_hasPullback _ _).flip ((SSet.modelCategoryQuillen.fibration_iff _).1 (hB n)))
  exact isFibrant_of_fibration (pullback.fst (horizontalWeightedLimitMap p ∂Δ[n]) (matchingMap B n))

theorem categorical_of_kan_fibration {A B : SSet.{u}} [B.Quasicategory] (p : A ⟶ B) [Fibration p] :
    SSet.categoricalFibrations p := by
  have hp : (fibrations SSet) p := mem_fibrations p
  rw [kanFibrations_eq_left_inf_right] at hp
  have hl : leftFibrations p := hp.1
  exact SSet.categoricalFibrations_of_quasicategoryIsofibrations ((SSet.quasicategoryIsofibrations_iff _).2
    ⟨⟨leftFibrations_le_innerFibrations _ hl⟩, leftAnodyneExtensions_coherentSource p hl⟩)

theorem compare_lifts {X E B : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X) (a : Vertex X)
    {p : E ⟶ B} (hp : IsReedyFibration p) (hB : IsReedyFibrant B) : HasLiftingProperty (compare X a) p := by
  apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching
  · intro n
    exact ⟨(NatTrans.mono_iff_mono_app _).1 (mono_compare X a) _, vertical_rows_categorical hX a n⟩
  · intro n
    let : (relativeMatchingObject p n).KanComplex := relativeMatching_kan hp hB n
    let : Fibration (relativeMatchingMap p n) := hp n
    exact categorical_of_kan_fibration _
/-- Evaluation of a bisimplicial pushout-product at one horizontal degree. -/
def verticalRowPushout {D H K L : BisimplicialSet.{u}} {c : D ⟶ H} {j : K ⟶ L}
    (s : (curriedTensor BisimplicialSet.{u}).PushoutObjObj c j) (n : ℕ) :
    (curriedTensor SSet).PushoutObjObj (c.app (op ⦋n⦌)) (j.app (op ⦋n⦌)) where
  pt := s.pt.obj (op ⦋n⦌)
  inl := s.inl.app (op ⦋n⦌)
  inr := s.inr.app (op ⦋n⦌)
  isPushout := s.isPushout.app (op ⦋n⦌)
  ι := s.ι.app (op ⦋n⦌)
  inl_ι := NatTrans.congr_app s.inl_ι _
  inr_ι := NatTrans.congr_app s.inr_ι _

theorem compare_pushout_lifts {X E B : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X) (a : Vertex X)
    {K L : SSet.{u}} (j : K ⟶ L) [Mono j]
    (s : (curriedTensor BisimplicialSet.{u}).PushoutObjObj (compare X a) (QFM.vreindex j))
    {p : E ⟶ B} (hp : IsReedyFibration p) (hB : IsReedyFibrant B) : HasLiftingProperty s.ι p := by
  apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching
  · intro n
    let : Mono ((compare X a).app (op ⦋n⦌)) := (NatTrans.mono_iff_mono_app _).1 (mono_compare X a) _
    let : Mono ((QFM.vreindex j).app (op ⦋n⦌)) := inferInstanceAs (Mono j)
    exact SSet.categoricalAnodyneExtensions_pushoutObjObjι (verticalRowPushout s n)
      (.inl (vertical_rows_categorical hX a n))
  · intro n
    let : (relativeMatchingObject p n).KanComplex := relativeMatching_kan hp hB n
    let : Fibration (relativeMatchingMap p n) := hp n
    exact categorical_of_kan_fibration _
end
end NativeYoneda.Pointed
#print axioms NativeYoneda.Pointed.relativeMatching_kan
#print axioms NativeYoneda.Pointed.compare_lifts
#print axioms NativeYoneda.Pointed.compare_pushout_lifts
