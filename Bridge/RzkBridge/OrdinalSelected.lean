module

public import RzkBridge.OrdinalLift

/-!
# Classification within the common ambient family

All levels use the same type of selected tables. Smallness is tested on
the actual fibers of the canonical projection. Changing the bound only
changes a proof, so both decoding laws hold as equalities of tables.
-/

@[expose] public section

open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {κ ν μ : Cardinal.{u}} {B X : BisimplicialSet.{u}}

/-- Apply the level bound to the canonical display of labels. -/
def RealizedTable.Small (κ : Cardinal.{u}) (T : RealizedTable μ μ B) : Prop :=
  HasSmallFibers T.display.proj κ

theorem RealizedTable.small_iff (T : RealizedTable μ μ B) :
    T.Small κ ↔ T.val.Realizable κ := by
  constructor
  · intro h
    let r := T.property.regular
    let A : SmallReedyDisplay B κ := ⟨_, r.proj, T.display.reedy, h⟩
    exact ⟨A, r.charts (r.bounded h), r.charts_table (r.bounded h)⟩
  · intro h
    exact (T.val.projection_of_bisimplex fun _ _ b => h.reindex b).2

theorem RealizedTable.Small.reindex {T : RealizedTable μ μ B} (h : T.Small κ)
    (g : X ⟶ B) : (T.reindex g).Small κ :=
  (T.reindex g).small_iff.mpr ((T.small_iff.mp h).reindex g)

theorem RealizedTable.Small.mono {T : RealizedTable μ μ B} (h : T.Small κ) (le : κ ≤ ν) :
    T.Small ν :=
  T.small_iff.mpr ((T.small_iff.mp h).mono le)

/-- Decode all levels into one type of selected displays. -/
def ordinalDecode (le : κ ≤ μ) (f : B ⟶ ordinalCodes κ μ) : RealizedTable μ μ B :=
  (decodeOrdinal f).raiseBound le

theorem ordinalDecode_small (le : κ ≤ μ) (f : B ⟶ ordinalCodes κ μ) :
    (ordinalDecode le f).Small κ :=
  (decodeOrdinal f).display.small

theorem ordinalDecode_precomp (le : κ ≤ μ) (g : X ⟶ B) (f : B ⟶ ordinalCodes κ μ) :
    ordinalDecode le (g ≫ f) = (ordinalDecode le f).reindex g := rfl

theorem ordinalDecode_inclusion (h : κ ≤ ν) (le : ν ≤ μ) (f : B ⟶ ordinalCodes κ μ) :
    ordinalDecode le (f ≫ ordinalInclusion μ h) = ordinalDecode (h.trans le) f := by
  rw [ordinalDecode, decodeOrdinal_inclusion]
  rfl

def ordinalClassify (T : RealizedTable μ μ B) (h : T.Small κ) : B ⟶ ordinalCodes κ μ :=
  (show RealizedTable κ μ B from ⟨T.val, T.small_iff.mp h⟩).code

theorem ordinalDecode_classify (le : κ ≤ μ) (T : RealizedTable μ μ B) (h : T.Small κ) :
    ordinalDecode le (ordinalClassify T h) = T := by
  unfold ordinalDecode ordinalClassify
  rw [decodeOrdinal_code]
  rfl

theorem ordinalClassify_decode (le : κ ≤ μ) (f : B ⟶ ordinalCodes κ μ) :
    ordinalClassify (ordinalDecode le f) (ordinalDecode_small le f) = f :=
  code_decodeOrdinal f

theorem ordinalClassify_reindex (T : RealizedTable μ μ B) (h : T.Small κ) (g : X ⟶ B) :
    ordinalClassify (T.reindex g) (h.reindex g) = g ≫ ordinalClassify T h :=
  RealizedTable.code_reindex (show RealizedTable κ μ B from ⟨T.val, T.small_iff.mp h⟩) g

end RzkBridge
