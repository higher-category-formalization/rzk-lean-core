module

public import RzkBridge.OrdinalTables
public import RzkBridge.BisimplexRestriction

/-!
# Bisimplicial codes for small displays in selected coordinates

Use the table of cuts and graphs over each representable. The code
of a charted display is independent of a choice of pullback. Equality
of classifying maps recovers every cut and every graph. This does not
assert that uncharted total spaces are equal.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {κ μ : Cardinal.{u}} {X B : BisimplicialSet.{u}}

/-- The bisimplicial set of realizable ordinal tables on representables. -/
abbrev ordinalCodes (κ μ : Cardinal.{u}) : BisimplicialSet.{u} :=
  bisimplexRestriction (ordinalTablePresheaf κ μ)

/-- Evaluate each cell by restricting the whole table to its bisimplex. -/
def RealizedTable.code (T : RealizedTable κ μ B) : B ⟶ ordinalCodes κ μ :=
  classify (ordinalTablePresheaf κ μ) T

theorem RealizedTable.code_apply (T : RealizedTable κ μ B) {i j : Degree}
    (x : (B.obj i).obj j) :
    (T.code.app i).app j x = T.reindex (bisimplexMap x) := rfl

theorem RealizedTable.code_reindex (T : RealizedTable κ μ B) (f : X ⟶ B) :
    (T.reindex f).code = f ≫ T.code :=
  classify_natural (ordinalTablePresheaf κ μ) f T

/-- Read the local table at the identity cell of each probe. -/
def ordinalTableOf (f : B ⟶ ordinalCodes κ μ) : OrdinalTable μ B where
  cut {i j} x :=
    let T : RealizedTable κ μ (bisimplex i.unop.len j.unop.len) := (f.app i).app j x
    T.val.cut (bisimplexId i.unop.len j.unop.len)
  graph {i _ j _} α β x :=
    let T : RealizedTable κ μ (bisimplex i.unop.len j.unop.len) := (f.app i).app j x
    T.val.graph α β (bisimplexId i.unop.len j.unop.len)

theorem ordinalTableOf_comp (g : X ⟶ B) (f : B ⟶ ordinalCodes κ μ) :
    ordinalTableOf (g ≫ f) = (ordinalTableOf f).reindex g := rfl

theorem RealizedTable.ordinalTableOf_code (T : RealizedTable κ μ B) :
    ordinalTableOf T.code = T.val := by
  apply OrdinalTable.ext
  · funext i j x
    exact congrArg T.val.cut (bisimplexMap_id x)
  · funext i i' j j' α β x
    exact congrArg (T.val.graph α β) (bisimplexMap_id x)

/-- The identity pairs recover both the fiber bounds and the actions.
No global choice of representatives enters the equality. -/
theorem RealizedTable.code_injective :
    Function.Injective (RealizedTable.code (κ := κ) (μ := μ) (B := B)) := by
  intro T S same
  apply Subtype.ext
  rw [← T.ordinalTableOf_code, same, S.ordinalTableOf_code]

/-- The table read from a map on a representable is the given local code. -/
theorem ordinalTableOf_bisimplex {m n : ℕ} (f : bisimplex m n ⟶ ordinalCodes κ μ) :
    ordinalTableOf f = (show RealizedTable κ μ (bisimplex m n) from
      bisimplexEquiv m n _ f).val := by
  obtain ⟨T, rfl⟩ := (bisimplexEquiv m n _).symm.surjective f
  rw [Equiv.apply_symm_apply]
  let S : RealizedTable κ μ (bisimplex m n) := T
  have h : S.code = (bisimplexEquiv m n (ordinalCodes κ μ)).symm T :=
    classify_bisimplex (ordinalTablePresheaf κ μ) (m := m) (n := n) S
  exact (congrArg ordinalTableOf h.symm).trans S.ordinalTableOf_code

theorem ordinalTableOf_locally_realizable (f : B ⟶ ordinalCodes κ μ)
    (m n : ℕ) (b : bisimplex m n ⟶ B) :
    ((ordinalTableOf f).reindex b).Realizable κ := by
  rw [← ordinalTableOf_comp, ordinalTableOf_bisimplex]
  exact (show RealizedTable κ μ (bisimplex m n) from bisimplexEquiv m n _ (b ≫ f)).property

/-- For the reverse direction of classification it remains to assemble
the local realizations into an actual small display. -/
theorem RealizedTable.code_eq_iff (T : RealizedTable κ μ B) (f : B ⟶ ordinalCodes κ μ) :
    T.code = f ↔ T.val = ordinalTableOf f := by
  refine ⟨fun h => by rw [← h, T.ordinalTableOf_code], fun h => ?_⟩
  ext i j x
  change T.reindex (bisimplexMap x) = (show RealizedTable κ μ _ from (f.app i).app j x)
  apply Subtype.ext
  change T.val.reindex (bisimplexMap x) = _
  rw [h, ← ordinalTableOf_comp, ordinalTableOf_bisimplex, bisimplexEquiv_apply,
    NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, bisimplexMap_id]

/-- A supplied cartesian extension over a mono can be charted so that
the old classifying map is recovered exactly. -/
theorem RealizedTable.code_extend {A : SmallReedyDisplay B κ} {D : SmallReedyDisplay X κ}
    {a : D.total ⟶ A.total} {f : X ⟶ B} [Mono f]
    (C : OrdinalCharts κ μ D.proj) (le : κ ≤ μ) (h : IsPullback a D.proj A.proj f) :
    f ≫ (ofCharts A (C.extend le h)).code = (ofCharts D C).code := by
  rw [← code_reindex, ofCharts_extend]

end RzkBridge
