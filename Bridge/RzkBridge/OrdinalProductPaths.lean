import RzkBridge.OrdinalIdentity
import RzkBridge.OrdinalPairs

/-!
# Vertical paths in selected ordinal products

The ordinary product is the selected sum with the second family pulled back
along the first display. Its vertical paths have the two literal product
coordinates. This is the geometric path comparison for the product operations
in sHoTT `06-sigma`.
-/

open CategoryTheory Limits MonoidalCategory Semantics
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay (Over precompose)

namespace RzkBridge.OrdinalProductPaths

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {μ : Cardinal.{u}} {Γ T U : BisimplicialSet.{u}}
variable (A B : RealizedTable μ μ Γ) (reg : μ.IsRegular)

/-- The selected sum of `A` with the weakening of `B` over `A`. -/
abbrev product := A.sigma (B.reindex A.display.proj) reg

private def comparison :
    (B.reindex A.display.proj).display.total ≅ (product A B reg).display.total := by
  letI := A.sigmaComparison_isIso (B.reindex A.display.proj) reg
  exact asIso (A.sigmaComparison (B.reindex A.display.proj) reg)

private theorem comparison_proj :
    (comparison A B reg).hom ≫ (product A B reg).display.proj =
      (B.reindex A.display.proj).display.proj ≫ A.display.proj :=
  (A.sigmaComparison_pullback (B.reindex A.display.proj) reg).w.trans (Category.comp_id _)

/-- First projection through the inverse comparison of the selected sum. -/
def left : (product A B reg).Hom A := by
  refine ⟨(comparison A B reg).inv ≫ (B.reindex A.display.proj).display.proj, ?_⟩
  rw [Category.assoc, ← comparison_proj, Iso.inv_hom_id_assoc]

/-- Second projection through the base-change map to the original `B`. -/
def right : (product A B reg).Hom B := by
  refine ⟨(comparison A B reg).inv ≫ B.property.regular.reindexMap A.display.proj, ?_⟩
  rw [Category.assoc, (B.display_reindex A.display.proj).w, ← Category.assoc]
  exact (left A B reg).property

/-- The projections exhibit the selected total as the indicated pullback. -/
theorem productPullback : IsPullback (right A B reg).val (left A B reg).val
    B.display.proj A.display.proj := by
  refine (B.display_reindex A.display.proj).of_iso' (comparison A B reg).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;>
    simp [left, right]

private def mapBody {C D : RealizedTable μ μ Γ} (f : C.Hom D)
    (s t : Section (ordinalSplit μ) C) (τ : T ⟶ Γ) (c : VerticalPath.Body C s t τ) :
    VerticalPath.Body D ((ordinalComprehension μ).mapSection f s)
      ((ordinalComprehension μ).mapSection f t) τ := by
  refine ⟨c.val ≫ f.val, ?_, ?_, ?_⟩
  · rw [Category.assoc, f.property, c.property.1]
  · change verticalEndpoint T 0 ≫ c.val ≫ f.val = τ ≫ s.val ≫ f.val
    rw [← Category.assoc, c.property.2.1, Category.assoc]
  · change verticalEndpoint T 1 ≫ c.val ≫ f.val = τ ≫ t.val ≫ f.val
    rw [← Category.assoc, c.property.2.2, Category.assoc]

variable (s t : Section (ordinalSplit μ) (product A B reg))

local notation "L" => Comprehension.mapSection (ordinalComprehension μ) (left A B reg)
local notation "R" => Comprehension.mapSection (ordinalComprehension μ) (right A B reg)

/-- Pair sections by the installed dependent-sum introduction operation. -/
def pair (a : Section (ordinalSplit μ) A) (b : Section (ordinalSplit μ) B) :
    Section (ordinalSplit μ) (product A B reg) :=
  A.sigmaSections (B.reindex A.display.proj) reg
    ⟨a, (ordinalComprehension μ).reindex a.val
      ((ordinalComprehension μ).reindex A.display.proj b)⟩

/-- Both projections of the actual selected pair compute on the supplied sections. -/
theorem pair_projections (a : Section (ordinalSplit μ) A) (b : Section (ordinalSplit μ) B) :
    L (pair A B reg a b) = a ∧ R (pair A B reg a b) = b := by
  let P := ordinalComprehension μ
  let B' := B.reindex A.display.proj
  let b' := P.reindex A.display.proj b
  let q := P.pair a.val B' (P.reindex a.val b')
  let e := comparison A B reg
  constructor <;> apply Subtype.ext
  · change (q.val ≫ e.hom) ≫ e.inv ≫ B'.display.proj = a.val
    rw [Category.assoc, e.hom_inv_id_assoc]
    exact q.property
  · change (q.val ≫ e.hom) ≫ e.inv ≫ B.property.regular.reindexMap A.display.proj = b.val
    rw [Category.assoc, e.hom_inv_id_assoc,
      show q.val = a.val ≫ b'.val from P.pair_reindex a.val b', Category.assoc,
      show b'.val ≫ B.property.regular.reindexMap A.display.proj = A.display.proj ≫ b.val from
        P.pair_reindex A.display.proj b, ← Category.assoc,
      show a.val ≫ A.display.proj = 𝟙 Γ from a.property, Category.id_comp]

/-- A cylinder in the selected product is determined by its two projected
cylinders, with the same parameter map and the supplied endpoints. -/
def bodyEquiv (τ : T ⟶ Γ) :
    VerticalPath.Body (product A B reg) s t τ ≃
      VerticalPath.Body A (L s) (L t) τ × VerticalPath.Body B (R s) (R t) τ where
  toFun c := (mapBody (left A B reg) s t τ c, mapBody (right A B reg) s t τ c)
  invFun ab := by
    let square := productPullback A B reg
    have agree := ab.2.property.1.trans ab.1.property.1.symm
    let z := square.lift ab.2.val ab.1.val agree
    have hright : z ≫ (right A B reg).val = ab.2.val := square.lift_fst _ _ _
    have hleft : z ≫ (left A B reg).val = ab.1.val := square.lift_snd _ _ _
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [← (left A B reg).property, ← Category.assoc, hleft, ab.1.property.1]
    · apply square.hom_ext
      · change (verticalEndpoint T 0 ≫ z) ≫ (right A B reg).val =
          (τ ≫ s.val) ≫ (right A B reg).val
        rw [Category.assoc, hright, ab.2.property.2.1]
        exact (Category.assoc _ _ _).symm
      · change (verticalEndpoint T 0 ≫ z) ≫ (left A B reg).val =
          (τ ≫ s.val) ≫ (left A B reg).val
        rw [Category.assoc, hleft, ab.1.property.2.1]
        exact (Category.assoc _ _ _).symm
    · apply square.hom_ext
      · change (verticalEndpoint T 1 ≫ z) ≫ (right A B reg).val =
          (τ ≫ t.val) ≫ (right A B reg).val
        rw [Category.assoc, hright, ab.2.property.2.2]
        exact (Category.assoc _ _ _).symm
      · change (verticalEndpoint T 1 ≫ z) ≫ (left A B reg).val =
          (τ ≫ t.val) ≫ (left A B reg).val
        rw [Category.assoc, hleft, ab.1.property.2.2]
        exact (Category.assoc _ _ _).symm
  left_inv c := by
    apply Subtype.ext
    apply (productPullback A B reg).hom_ext
    · exact (productPullback A B reg).lift_fst _ _ _
    · exact (productPullback A B reg).lift_snd _ _ _
  right_inv ab := by
    apply Prod.ext <;> apply Subtype.ext
    · exact (productPullback A B reg).lift_snd _ _ _
    · exact (productPullback A B reg).lift_fst _ _ _

variable (hμ : μ.IsInaccessible)

/-- Generalized elements of the actual selected vertical path display. -/
abbrev PathAt (C : RealizedTable μ μ Γ) (x y : Section (ordinalSplit μ) C) (τ : T ⟶ Γ) :=
  Over (VerticalPath.form C x y hμ).display.proj τ

/-- The equivalence of paths through the two actual projection maps. -/
def pathEquiv (τ : T ⟶ Γ) :
    PathAt hμ (product A B reg) s t τ ≃ PathAt hμ A (L s) (L t) τ × PathAt hμ B (R s) (R t) τ :=
  (VerticalPath.pathsOver (product A B reg) s t hμ τ).trans
    ((bodyEquiv A B reg s t τ).trans
      (Equiv.prodCongr (VerticalPath.pathsOver A (L s) (L t) hμ τ).symm
        (VerticalPath.pathsOver B (R s) (R t) hμ τ).symm))

/-- The two readbacks postcompose the very same cylinder with the two
product projections. -/
theorem pathEquiv_cylinders (τ : T ⟶ Γ) (z : PathAt hμ (product A B reg) s t τ) :
    let c := VerticalPath.pathsOver (product A B reg) s t hμ τ z
    let w := pathEquiv A B reg s t hμ τ z
    (VerticalPath.pathsOver A (L s) (L t) hμ τ w.1).val = c.val ≫ (left A B reg).val ∧
      (VerticalPath.pathsOver B (R s) (R t) hμ τ w.2).val = c.val ≫ (right A B reg).val := by
  simp [pathEquiv, bodyEquiv, mapBody]

/-- Both actual path projections commute with every change of test object. -/
theorem pathEquiv_precompose (τ : T ⟶ Γ) (z : PathAt hμ (product A B reg) s t τ) (g : U ⟶ T) :
    pathEquiv A B reg s t hμ (g ≫ τ) (precompose z g) =
      (precompose (pathEquiv A B reg s t hμ τ z).1 g,
        precompose (pathEquiv A B reg s t hμ τ z).2 g) := by
  have h := pathEquiv_cylinders A B reg s t hμ (g ≫ τ) (precompose z g)
  have k := pathEquiv_cylinders A B reg s t hμ τ z
  apply Prod.ext
  · apply (VerticalPath.pathsOver A (L s) (L t) hμ (g ≫ τ)).injective
    apply Subtype.ext
    rw [h.1, VerticalPath.pathsOver_precompose, VerticalPath.pathsOver_precompose, k.1, Category.assoc]
  · apply (VerticalPath.pathsOver B (R s) (R t) hμ (g ≫ τ)).injective
    apply Subtype.ext
    rw [h.2, VerticalPath.pathsOver_precompose, VerticalPath.pathsOver_precompose, k.2, Category.assoc]

/-- The installed reflexive term has the two installed reflexive images. -/
theorem pathEquiv_refl :
    pathEquiv A B reg s s hμ (𝟙 Γ) (VerticalPath.refl (product A B reg) s hμ) =
      (VerticalPath.refl A (L s) hμ, VerticalPath.refl B (R s) hμ) := by
  have h := pathEquiv_cylinders A B reg s s hμ (𝟙 Γ) (VerticalPath.refl (product A B reg) s hμ)
  apply Prod.ext
  · apply (VerticalPath.sections A (L s) (L s) hμ).injective
    apply Subtype.ext
    change (VerticalPath.pathsOver A (L s) (L s) hμ (𝟙 Γ) _).val = _
    refine h.1.trans ?_
    change (VerticalPath.sections (product A B reg) s s hμ
      (VerticalPath.refl (product A B reg) s hμ)).val ≫ (left A B reg).val = _
    rw [VerticalPath.sections_refl, VerticalPath.sections_refl, Category.assoc]
    rfl
  · apply (VerticalPath.sections B (R s) (R s) hμ).injective
    apply Subtype.ext
    change (VerticalPath.pathsOver B (R s) (R s) hμ (𝟙 Γ) _).val = _
    refine h.2.trans ?_
    change (VerticalPath.sections (product A B reg) s s hμ
      (VerticalPath.refl (product A B reg) s hμ)).val ≫ (right A B reg).val = _
    rw [VerticalPath.sections_refl, VerticalPath.sections_refl, Category.assoc]
    rfl

end

end RzkBridge.OrdinalProductPaths
