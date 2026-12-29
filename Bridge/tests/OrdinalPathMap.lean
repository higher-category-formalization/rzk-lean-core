import RzkBridge

open CategoryTheory MonoidalCategory Semantics
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge RzkBridge.OrdinalPathMap

namespace RzkBridge.OrdinalPathMap.Tests

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Pt := pointContext.{0}

/-- Two display maps agree on the supplied endpoint. The identity retains the
same nonconstant loop, while the fiberwise constant map gives reflexivity. -/
theorem distinct_images {μ : Cardinal.{0}} (hμ : μ.IsInaccessible) :
    ∃ (A : RealizedTable μ μ Pt) (a : Section (ordinalSplit μ) A)
      (p : Section (ordinalSplit μ) (VerticalPath.form A a a hμ)) (q : A.Hom A)
      (ha : a.val ≫ q.val = a.val),
      atTest hμ ((ordinalSplit μ).idTyHom A) a a a a (Category.comp_id _) (Category.comp_id _)
          (𝟙 Pt) p ≠ atTest hμ q a a a a ha ha (𝟙 Pt) p ∧
        atTest hμ q a a a a ha ha (𝟙 Pt) p = VerticalPath.refl A a hμ := by
  obtain ⟨A, a, loop, different, over, leftEnd, rightEnd⟩ := VerticalControl.nonconstant_loop hμ
  have ha₀ : a.val ≫ A.display.proj = 𝟙 Pt := a.property
  let q : A.Hom A :=
    ⟨A.display.proj ≫ a.val, by rw [Category.assoc, ha₀, Category.comp_id]⟩
  have ha : a.val ≫ q.val = a.val := by
    change a.val ≫ A.display.proj ≫ a.val = a.val
    rw [← Category.assoc, ha₀, Category.id_comp]
  let cylinder : VerticalPath.Body A a a (𝟙 Pt) :=
    ⟨loop, by simpa only [Category.comp_id] using over,
      by simpa only [Category.id_comp] using leftEnd,
      by simpa only [Category.id_comp] using rightEnd⟩
  let p := (VerticalPath.sections A a a hμ).symm cylinder
  have read : (VerticalPath.sections A a a hμ p).val = loop :=
    congrArg Subtype.val ((VerticalPath.sections A a a hμ).apply_symm_apply cylinder)
  have notRefl : p ≠ VerticalPath.refl A a hμ := by
    intro eq
    apply different
    exact read.symm.trans ((congrArg (fun x => (VerticalPath.sections A a a hμ x).val) eq).trans
      (VerticalPath.sections_refl A a hμ))
  have keep : atTest hμ ((ordinalSplit μ).idTyHom A) a a a a
      (Category.comp_id _) (Category.comp_id _) (𝟙 Pt) p = p := by
    apply Subtype.ext
    change p.val ≫ (map hμ ((ordinalSplit μ).idTyHom A) a a a a _ _).val = p.val
    rw [map_id]
    exact Category.comp_id _
  have collapse : atTest hμ q a a a a ha ha (𝟙 Pt) p = VerticalPath.refl A a hμ := by
    apply (VerticalPath.sections A a a hμ).injective
    apply Subtype.ext
    change (VerticalPath.pathsOver A a a hμ (𝟙 Pt) (atTest hμ q a a a a ha ha (𝟙 Pt) p)).val = _
    rw [atTest_cylinder]
    change (VerticalPath.sections A a a hμ p).val ≫ (A.display.proj ≫ a.val) = _
    rw [read, ← Category.assoc, over, VerticalPath.sections_refl]
  refine ⟨A, a, p, q, ha, ?_, collapse⟩
  rw [keep, collapse]
  exact notRefl

#print axioms map
#print axioms atTest
#print axioms atTest_cylinder
#print axioms map_unique
#print axioms map_id
#print axioms map_comp
#print axioms atTest_refl
#print axioms distinct_images

end

end RzkBridge.OrdinalPathMap.Tests
