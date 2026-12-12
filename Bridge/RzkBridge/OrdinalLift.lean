module

public import RzkBridge.OrdinalGeneric

/-!
# Inclusions of ordinal classifiers at a fixed ambient ordinal

The fiber bound can increase while the ambient ordinal stays fixed.
Only the smallness proofs change, so the tables and their decoded
projections are preserved strictly.
-/

@[expose] public section

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {κ κ' κ'' μ : Cardinal.{u}} {E B X : BisimplicialSet.{u}}

/-- Retain the same projection and weaken the fiber bound. -/
def SmallReedyDisplay.raiseBound (A : SmallReedyDisplay B κ) (h : κ ≤ κ') :
    SmallReedyDisplay B κ' where
  total := A.total
  proj := A.proj
  reedy := A.reedy
  small b := (A.small b).trans_le (Cardinal.lift_le.mpr h)

/-- Retain the original cut and labeling at the larger bound. -/
def OrdinalChart.raiseBound {S : Type u} (C : OrdinalChart κ μ S) (h : κ ≤ κ') :
    OrdinalChart κ' μ S where
  cut := C.cut
  small := C.small.trans_le (Cardinal.ord_mono h)
  label := C.label
  range_eq := C.range_eq

def OrdinalCharts.raiseBound {p : E ⟶ B} (C : OrdinalCharts κ μ p) (h : κ ≤ κ') :
    OrdinalCharts κ' μ p where
  chart b := (C.chart b).raiseBound h

theorem OrdinalCharts.raiseBound_table {p : E ⟶ B} (C : OrdinalCharts κ μ p) (h : κ ≤ κ') :
    (C.raiseBound h).table = C.table := by
  apply OrdinalTable.ext
  · rfl
  · funext m m' n n' α β x
    ext ⟨s, t⟩
    exact ((C.raiseBound h).mem_graph α β x s t).trans (C.mem_graph α β x s t).symm

theorem OrdinalTable.Realizable.mono {T : OrdinalTable μ B} (r : T.Realizable κ)
    (h : κ ≤ κ') : T.Realizable κ' := by
  obtain ⟨A, C, rfl⟩ := r
  exact ⟨A.raiseBound h, C.raiseBound h, C.raiseBound_table h⟩

namespace RealizedTable

/-- Inclusion of the same table, without selecting a new realization. -/
def raiseBound (T : RealizedTable κ μ B) (h : κ ≤ κ') : RealizedTable κ' μ B :=
  ⟨T.val, T.property.mono h⟩

theorem raiseBound_val (T : RealizedTable κ μ B) (h : κ ≤ κ') :
    (T.raiseBound h).val = T.val := rfl

theorem raiseBound_ofCharts (A : SmallReedyDisplay B κ) (C : OrdinalCharts κ μ A.proj)
    (h : κ ≤ κ') :
    (ofCharts A C).raiseBound h = ofCharts (A.raiseBound h) (C.raiseBound h) :=
  Subtype.ext (C.raiseBound_table h).symm

theorem raiseBound_id (T : RealizedTable κ μ B) : T.raiseBound le_rfl = T := rfl

theorem raiseBound_comp (T : RealizedTable κ μ B) (h : κ ≤ κ') (k : κ' ≤ κ'') :
    (T.raiseBound h).raiseBound k = T.raiseBound (h.trans k) := rfl

theorem raiseBound_reindex (T : RealizedTable κ μ B) (h : κ ≤ κ') (g : X ⟶ B) :
    (T.reindex g).raiseBound h = (T.raiseBound h).reindex g := rfl

theorem raiseBound_injective (h : κ ≤ κ') :
    Function.Injective (fun T : RealizedTable κ μ B => T.raiseBound h) := by
  intro T S e
  apply Subtype.ext
  exact congrArg (fun R : RealizedTable κ' μ B => R.val) e

theorem raiseBound_display (T : RealizedTable κ μ B) (h : κ ≤ κ') :
    (T.raiseBound h).display = T.display.raiseBound h := rfl

theorem raiseBound_proj (T : RealizedTable κ μ B) (h : κ ≤ κ') :
    (T.raiseBound h).display.proj = T.display.proj := rfl

end RealizedTable

/-- Classify the generic table at the larger bound. -/
def ordinalInclusion (μ : Cardinal.{u}) (h : κ ≤ κ') : ordinalCodes κ μ ⟶ ordinalCodes κ' μ :=
  ((decodeOrdinal (𝟙 (ordinalCodes κ μ))).raiseBound h).code

/-- On cells this is the inclusion of the original local table. -/
theorem ordinalInclusion_apply (h : κ ≤ κ') {i j : Degree}
    (x : ((ordinalCodes κ μ).obj i).obj j) :
    ((ordinalInclusion μ h).app i).app j x =
      (show RealizedTable κ μ (bisimplex i.unop.len j.unop.len) from x).raiseBound h := by
  rw [ordinalInclusion, RealizedTable.code_apply, ← RealizedTable.raiseBound_reindex,
    ← decodeOrdinal_precomp, Category.comp_id]
  apply Subtype.ext
  change ordinalTableOf (bisimplexMap x) = _
  rw [ordinalTableOf_bisimplex, bisimplexEquiv_apply, bisimplexMap_id]
  rfl

theorem decodeOrdinal_inclusion (f : B ⟶ ordinalCodes κ μ) (h : κ ≤ κ') :
    decodeOrdinal (f ≫ ordinalInclusion μ h) = (decodeOrdinal f).raiseBound h := by
  rw [decodeOrdinal_precomp, ordinalInclusion, decodeOrdinal_code,
    ← RealizedTable.raiseBound_reindex, ← decodeOrdinal_precomp, Category.comp_id]

theorem RealizedTable.code_raiseBound (T : RealizedTable κ μ B) (h : κ ≤ κ') :
    (T.raiseBound h).code = T.code ≫ ordinalInclusion μ h := by
  rw [← code_decodeOrdinal (T.code ≫ _), decodeOrdinal_inclusion, decodeOrdinal_code]

theorem ordinalInclusion_id (κ μ : Cardinal.{u}) :
    ordinalInclusion μ (le_refl κ) = 𝟙 (ordinalCodes κ μ) := by
  rw [ordinalInclusion, RealizedTable.raiseBound_id, code_decodeOrdinal]

theorem ordinalInclusion_comp (μ : Cardinal.{u}) (h : κ ≤ κ') (k : κ' ≤ κ'') :
    ordinalInclusion μ h ≫ ordinalInclusion μ k = ordinalInclusion μ (h.trans k) := by
  rw [ordinalInclusion, ← RealizedTable.code_raiseBound, RealizedTable.raiseBound_comp]
  rfl

instance ordinalInclusion_mono (μ : Cardinal.{u}) (h : κ ≤ κ') :
    Mono (ordinalInclusion μ h) where
  right_cancellation f g e := by
    have he := congrArg decodeOrdinal e
    rw [decodeOrdinal_inclusion, decodeOrdinal_inclusion] at he
    exact ordinalCodeEquiv.symm.injective (RealizedTable.raiseBound_injective h he)

theorem decodeOrdinal_inclusion_display (f : B ⟶ ordinalCodes κ μ) (h : κ ≤ κ') :
    (decodeOrdinal (f ≫ ordinalInclusion μ h)).display = (decodeOrdinal f).display.raiseBound h := by
  rw [decodeOrdinal_inclusion, RealizedTable.raiseBound_display]

/-- The lower generic projection is a pullback of the higher one along
the inclusion of codes. -/
theorem ordinalInclusion_isPullback (μ : Cardinal.{u}) (h : κ ≤ κ') :
    ∃ a : (ordinalGeneric κ μ).total ⟶ (ordinalGeneric κ' μ).total,
      IsPullback a (ordinalGeneric κ μ).proj (ordinalGeneric κ' μ).proj (ordinalInclusion μ h) := by
  have p := decodeOrdinal_isPullback (ordinalInclusion μ h)
  rw [ordinalInclusion, decodeOrdinal_code] at p
  exact p

end RzkBridge
