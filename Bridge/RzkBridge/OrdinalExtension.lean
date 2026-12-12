module

public import RzkBridge.OrdinalGeneric
public import RzkBridge.ReedyLifting

/-!
# Reduction of fibrancy to the extension of actual displays

Only the exterior boundary–horn generators occur in the criterion.
There is no demand to extend across every monomorphism.
-/

@[expose] public section

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

/-- The prescribed restriction is an actual cartesian square with the given
display on the left. Neither charts nor codes occur in this condition. -/
def ExtendsSmallReedyDisplays (κ : Cardinal.{u}) : Prop :=
  ∀ ⦃X Y : BisimplicialSet.{u}⦄ (j : X ⟶ Y), reedyGeneratingTrivialCofibrations j →
    ∀ D : SmallReedyDisplay X κ, ∃ A : SmallReedyDisplay Y κ, ∃ a : D.total ⟶ A.total,
      IsPullback a D.proj A.proj j

/-- This identifies the remaining existence problem for fibrancy. The
generic small relative Reedy fibration is available in both directions. -/
theorem ordinalCodes_fibrant_iff {κ μ : Cardinal.{u}} (le : κ ≤ μ) :
    IsReedyFibrant (ordinalCodes κ μ) ↔ ExtendsSmallReedyDisplays κ := by
  rw [isReedyFibrant_iff_extends]
  constructor
  · intro h X Y j hj D
    let C := D.ordinalCharts le
    obtain ⟨g, hg⟩ := h j hj (RealizedTable.ofCharts D C).code
    obtain ⟨b, hb⟩ := OrdinalCharts.classifies (A := D) C
    obtain ⟨c, hc⟩ := decodeOrdinal_isPullback g
    rw [← hg] at hb
    exact ⟨(decodeOrdinal g).display, _, hb.of_right' hc⟩
  · intro h X Y j hj f
    let T := decodeOrdinal f
    have : Mono j := mono_of_reedyGeneratingTrivialCofibrations hj
    obtain ⟨A, a, ha⟩ := h j hj T.display
    refine ⟨_, (RealizedTable.code_extend (A := A) (D := T.display) T.charts le ha).trans ?_⟩
    rw [T.ofCharts_display]
    exact code_decodeOrdinal f

end RzkBridge
