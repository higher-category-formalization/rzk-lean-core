import RzkBridge.OrdinalBound
import RzkBridge.OrdinalExtension
import RzkBridge.ReedyClassifiers

/-!
# Coding a lower classifier in each larger universe

The extension hypothesis supplies Reedy fibrancy of the lower classifier.
A cardinal gap makes its map to the point small at the higher level.
Choosing charts at the common ambient bound keeps the cuts and both
action graphs fixed when the higher level changes.
-/

open CategoryTheory Limits Cardinal
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {κ ν μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (gap : 2 ^ κ < ν) (le : ν ≤ μ)
  (ext : ExtendsSmallReedyDisplays κ)

/-- The total space is the actual lower classifier. -/
noncomputable def lowerDisplay : SmallReedyDisplay pointContext.{u} ν where
  total := ordinalCodes κ μ
  proj := pointContextIsTerminal.from _
  reedy := (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    ((ordinalCodes_fibrant_iff (((cantor κ).trans gap).le.trans le)).mpr ext)
  small {m n} b := by
    apply lift_lt.mpr
    exact (mk_le_of_injective Subtype.val_injective).trans_lt
      ((mk_ordinalCodes_le hκ m n).trans_lt gap)

/-- A chart can use any bound above the size of its source. -/
private noncomputable def resizeChart {T : Type u} (C : OrdinalChart μ μ T)
    (small : #T < ν) : OrdinalChart ν μ T where
  cut := C.cut
  label := C.label
  range_eq := C.range_eq
  small := by
    rw [lt_ord, Ordinal.card_typein]
    exact (mk_congr C.intervalEquiv).symm.trans_lt small

/-- Choose charts once at the ambient bound, then retain the same labels. -/
noncomputable def lowerCharts : OrdinalCharts ν μ (lowerDisplay hκ gap le ext).proj where
  chart b := resizeChart
    (((lowerDisplay hκ (gap.trans_le le) le_rfl ext).ordinalCharts le_rfl).chart b)
    (lift_lt.mp ((lowerDisplay hκ gap le ext).small b))

/-- The table classified by the higher universe at the point. -/
noncomputable def lowerTable : RealizedTable ν μ pointContext :=
  RealizedTable.ofCharts (lowerDisplay hκ gap le ext) (lowerCharts hκ gap le ext)

theorem lowerTable_val_eq {ν' : Cardinal.{u}} (gap' : 2 ^ κ < ν') (le' : ν' ≤ μ) :
    (lowerTable hκ gap le ext).val = (lowerTable hκ gap' le' ext).val := rfl

/-- The lower universe code in any context. -/
noncomputable def lowerCode (B : BisimplicialSet.{u}) : B ⟶ ordinalCodes ν μ :=
  pointContextIsTerminal.from B ≫ (lowerTable hκ gap le ext).code

theorem lowerCode_precomp {X B : BisimplicialSet.{u}} (g : X ⟶ B) :
    g ≫ lowerCode hκ gap le ext B = lowerCode hκ gap le ext X := by
  rw [lowerCode, ← Category.assoc, pointContextIsTerminal.comp_from, lowerCode]

theorem decodeOrdinal_lowerCode (B : BisimplicialSet.{u}) :
    decodeOrdinal (lowerCode hκ gap le ext B) =
      (lowerTable hκ gap le ext).reindex (pointContextIsTerminal.from B) := by
  rw [lowerCode, decodeOrdinal_precomp, decodeOrdinal_code]

/-- Every admissible higher level reads the same table in any context. -/
theorem ordinalTableOf_lowerCode_eq {ν' : Cardinal.{u}} (gap' : 2 ^ κ < ν') (le' : ν' ≤ μ)
    (B : BisimplicialSet.{u}) :
    ordinalTableOf (lowerCode hκ gap le ext B) = ordinalTableOf (lowerCode hκ gap' le' ext B) := by
  simp only [lowerCode, ordinalTableOf_comp, RealizedTable.ordinalTableOf_code,
    lowerTable_val_eq hκ gap le ext gap' le']

/-- The lower classifier itself is the pullback of the generic display
along the global lower universe code. -/
theorem lowerCode_classifies :
    ∃ a : ordinalCodes κ μ ⟶ (ordinalGeneric ν μ).total,
      IsPullback a (pointContextIsTerminal.from _) (ordinalGeneric ν μ).proj
        (lowerCode hκ gap le ext pointContext) := by
  rw [lowerCode, pointContextIsTerminal.hom_ext (pointContextIsTerminal.from pointContext)
    (𝟙 pointContext), Category.id_comp]
  exact OrdinalCharts.classifies (A := lowerDisplay hκ gap le ext) (lowerCharts hκ gap le ext)

/-- In an arbitrary context the decoded display is a base change of
the lower classifier over the point. -/
theorem decodeOrdinal_lowerCode_isPullback (B : BisimplicialSet.{u}) :
    ∃ a : (decodeOrdinal (lowerCode hκ gap le ext B)).display.total ⟶ ordinalCodes κ μ,
      IsPullback a (decodeOrdinal (lowerCode hκ gap le ext B)).display.proj
        (pointContextIsTerminal.from _) (pointContextIsTerminal.from B) := by
  obtain ⟨a, ha⟩ := decodeOrdinal_isPullback (lowerCode hκ gap le ext B)
  obtain ⟨b, hb⟩ := lowerCode_classifies hκ gap le ext
  have h : IsPullback a (decodeOrdinal (lowerCode hκ gap le ext B)).display.proj
      (ordinalGeneric ν μ).proj
      (pointContextIsTerminal.from B ≫ lowerCode hκ gap le ext pointContext) := by
    rw [lowerCode_precomp]
    exact ha
  exact ⟨_, h.of_right' hb⟩

end RzkBridge
