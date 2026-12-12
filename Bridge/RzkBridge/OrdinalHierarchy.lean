import RzkBridge.OrdinalSections
import RzkBridge.OrdinalSelected
import RzkBridge.OrdinalLower
import Semantics.DecodedUniverses

/-!
# Finite stacks of selected ordinal universes

The cardinal gaps are sufficient for the classifiers to be small. The
extension property is a separate hypothesis at every level. The universe
operations do not depend on how shapes and restrictions are implemented.
-/

open CategoryTheory Cardinal
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

/-- All levels use the same ambient ordinal. Even the top classifier
must fit in the ambient family of types. -/
structure OrdinalHierarchy (μ : Cardinal.{u}) (height : ℕ) where
  size : Fin height → Cardinal.{u}
  infinite : ∀ i, ℵ₀ ≤ size i
  gap : ∀ {i j}, i < j → 2 ^ size i < size j
  outer : ∀ i, 2 ^ size i < μ
  extension : ∀ i, ExtendsSmallReedyDisplays (size i)

namespace OrdinalHierarchy

variable {μ : Cardinal.{u}} {height : ℕ} (H : OrdinalHierarchy μ height)
  {i j k : Fin height} {B D : BisimplicialSet.{u}}

theorem le (i : Fin height) : H.size i ≤ μ :=
  ((cantor _).trans (H.outer i)).le

theorem mono : Monotone H.size :=
  StrictMono.monotone (fun _ _ h => (cantor _).trans (H.gap h))

noncomputable def family (i : Fin height) : OrdinalFamily μ (ordinalCodes (H.size i) μ) :=
  OrdinalFamily.ofCharts (lowerDisplay (H.infinite i) (H.outer i) le_rfl (H.extension i))
    (lowerCharts (H.infinite i) (H.outer i) le_rfl (H.extension i))

abbrev Code (B : BisimplicialSet.{u}) (i : Fin height) :=
  Semantics.Section (ordinalSplit μ) ((H.family i).U B)

noncomputable def decode (i : Fin height) (a : H.Code B i) : RealizedTable μ μ B :=
  ordinalDecode (H.le i) ((H.family i).sections B a)

noncomputable def name (i : Fin height) (T : RealizedTable μ μ B)
    (h : T.Small (H.size i)) : H.Code B i :=
  ((H.family i).sections B).symm (ordinalClassify T h)

noncomputable def lower (h : i < j) (B : BisimplicialSet.{u}) : H.Code B j :=
  ((H.family j).sections B).symm
    (lowerCode (H.infinite i) (H.gap h) (H.le j) (H.extension i) B)

noncomputable def up (h : i ≤ j) (B : BisimplicialSet.{u}) :
    RealizedTable.Hom ((H.family i).U B) ((H.family j).U B) :=
  (H.family i).lift (H.family j) (ordinalInclusion μ (H.mono h)) B

noncomputable def lift (h : i ≤ j) (a : H.Code B i) : H.Code B j :=
  (ordinalComprehension μ).mapSection (H.up h B) a

noncomputable def subst (g : D ⟶ B) (a : H.Code B i) : H.Code D i :=
  ((ordinalComprehension μ).reindex g a).transport ((H.family i).stable g)

theorem read_lift (h : i ≤ j) (a : H.Code B i) :
    (H.family j).sections B (H.lift h a) =
    (H.family i).sections B a ≫ ordinalInclusion μ (H.mono h) :=
  (H.family i).sections_lift _ _ a

theorem read_subst (g : D ⟶ B) (a : H.Code B i) :
    (H.family i).sections D (H.subst g a) = g ≫ (H.family i).sections B a :=
  (H.family i).sections_reindex g a

theorem decode_name (T : RealizedTable μ μ B) (h : T.Small (H.size i)) :
    H.decode i (H.name i T h) = T := by
  unfold decode name
  rw [Equiv.apply_symm_apply, ordinalDecode_classify]

theorem decode_lower (h : i < j) (B : BisimplicialSet.{u}) :
    H.decode j (H.lower h B) = (H.family i).U B := by
  unfold decode lower
  rw [Equiv.apply_symm_apply, ordinalDecode, decodeOrdinal_lowerCode]
  rfl

theorem subst_lower (g : D ⟶ B) (h : i < j) :
    H.subst g (H.lower h B) = H.lower h D := by
  apply ((H.family j).sections D).injective
  rw [H.read_subst]
  unfold lower
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, lowerCode_precomp]

theorem lift_id (a : H.Code B i) : H.lift le_rfl a = a := by
  apply ((H.family i).sections B).injective
  rw [H.read_lift, ordinalInclusion_id, Category.comp_id]

theorem lift_comp (h : i ≤ j) (l : j ≤ k) (a : H.Code B i) :
    H.lift l (H.lift h a) = H.lift (h.trans l) a := by
  apply ((H.family k).sections B).injective
  rw [H.read_lift, H.read_lift, H.read_lift, Category.assoc, ordinalInclusion_comp]

theorem decode_lift (h : i ≤ j) (a : H.Code B i) :
    H.decode j (H.lift h a) = H.decode i a := by
  unfold decode
  rw [H.read_lift, ordinalDecode_inclusion]

theorem decode_subst (g : D ⟶ B) (a : H.Code B i) :
    H.decode i (H.subst g a) = (H.decode i a).reindex g := by
  unfold decode
  rw [H.read_subst, ordinalDecode_precomp]

theorem subst_lift (g : D ⟶ B) (h : i ≤ j) (a : H.Code B i) :
    H.subst g (H.lift h a) = H.lift h (H.subst g a) := by
  apply ((H.family j).sections D).injective
  rw [H.read_subst, H.read_lift, H.read_lift, H.read_subst, Category.assoc]

/-- Any shape and restriction layer on this split comprehension category
can use the same universe operations. No closure under type formers is
assumed or asserted here. -/
noncomputable def decoded (M : Semantics.CCTTWithShapes.{u+1,u,u})
    (e : M.toSplitComprehensionCat = ordinalSplit μ) :
    Semantics.DecodedUniverses M (e.symm ▸ ordinalComprehension μ) height := by
  cases M with
  | mk base shape restrict forget reindex law =>
    change base = ordinalSplit μ at e
    subst base
    exact {
      universes := {
        stack := {
          univCode := fun {B} i => (H.family i).U B
          liftCode := fun {B _ _} h => H.up h B }
        reindexType := fun g i => (H.family i).stable g }
      Small := fun i T => RealizedTable.Small (H.size i) T
      decode := fun i a => H.decode i a
      decodeSmall := fun i a => ordinalDecode_small (H.le i) ((H.family i).sections _ a)
      classify := fun i T h => H.name i T h
      decode_classify := fun _ T h => H.decode_name T h
      lowerCode := fun {B} _ _ h => H.lower h B
      decode_lowerCode := fun {B} _ _ h => H.decode_lower h B
      reindex_lowerCode := fun g _ _ h => H.subst_lower g h
      lift_id := fun _ a => H.lift_id a
      lift_comp := fun h l a => H.lift_comp h l a
      decode_lift := fun h a => H.decode_lift h a
      decode_reindex := fun g _ a => H.decode_subst g a
      reindex_lift := fun {_ _} g {_ _} h a => H.subst_lift g h a }

end OrdinalHierarchy

end RzkBridge
