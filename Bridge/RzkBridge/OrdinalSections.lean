import RzkBridge.OrdinalSplit
import RzkBridge.ReedyClassifiers

/-!
# Sections of constant families of realized tables

A charted display over the point gives a type in every context. Its
sections correspond to maps into the original total space, naturally
in the context and compatibly with maps between the represented objects.
-/

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

/-- A stable family whose canonical displays present the products with `X`. -/
structure OrdinalFamily (μ : Cardinal.{u}) (X : BisimplicialSet.{u}) where
  U : ∀ B : BisimplicialSet.{u}, RealizedTable μ μ B
  stable : ∀ {B D} (g : D ⟶ B), (U B).reindex g = U D
  map : ∀ B, (U B).display.total ⟶ X
  cartesian : ∀ B, IsPullback (map B) (U B).display.proj
    (pointContextIsTerminal.from X) (pointContextIsTerminal.from B)
  map_reindex : ∀ {B D} (g : D ⟶ B),
    Semantics.changeSource (M := ordinalSplit μ) (stable g)
      ((U B).property.regular.reindexMap g ≫ map B) = map D

namespace OrdinalFamily

variable {μ : Cardinal.{u}} {X Y B D : BisimplicialSet.{u}} (F : OrdinalFamily μ X)

/-- Project a section to its `X` coordinate. Pair any such map with
the identity to recover the section. -/
noncomputable def sections (B : BisimplicialSet.{u}) :
    Semantics.Section (ordinalSplit μ) (F.U B) ≃ (B ⟶ X) where
  toFun a := a.val ≫ F.map B
  invFun f :=
    let h := F.cartesian B
    ⟨h.lift f (𝟙 B) (pointContextIsTerminal.hom_ext _ _), h.lift_snd _ _ _⟩
  left_inv a := by
    let h := F.cartesian B
    exact Subtype.ext (h.hom_ext (h.lift_fst _ _ _) ((h.lift_snd _ _ _).trans a.property.symm))
  right_inv f := (F.cartesian B).lift_fst _ _ _

private theorem transport_comp {A A' : RealizedTable μ μ B} (e : A = A')
    (a : Semantics.Section (ordinalSplit μ) A) (k : A.display.total ⟶ X) :
    (a.transport e).val ≫ Semantics.changeSource (M := ordinalSplit μ) e k = a.val ≫ k := by
  cases e
  rfl

/-- Substitution corresponds to precomposition. -/
theorem sections_reindex (g : D ⟶ B) (a : Semantics.Section (ordinalSplit μ) (F.U B)) :
    F.sections D (((ordinalComprehension μ).reindex g a).transport (F.stable g)) =
      g ≫ F.sections B a := by
  let b := (ordinalComprehension μ).reindex g a
  have h : b.val ≫ (F.U B).property.regular.reindexMap g = g ≫ a.val :=
    (ordinalComprehension μ).pair_reindex g a
  change (b.transport (F.stable g)).val ≫ F.map D = g ≫ a.val ≫ F.map B
  rw [← F.map_reindex g, transport_comp]
  exact congrArg (fun k => k ≫ F.map B) h

/-- Lift a map of represented objects to a type morphism over each context. -/
noncomputable def lift (G : OrdinalFamily μ Y) (f : X ⟶ Y) (B : BisimplicialSet.{u}) :
    RealizedTable.Hom (F.U B) (G.U B) :=
  let h := G.cartesian B
  ⟨h.lift (F.map B ≫ f) (F.U B).display.proj (pointContextIsTerminal.hom_ext _ _),
    h.lift_snd _ _ _⟩

/-- The action of the lifted type morphism corresponds to postcomposition. -/
theorem sections_lift (G : OrdinalFamily μ Y) (f : X ⟶ Y)
    (a : Semantics.Section (ordinalSplit μ) (F.U B)) :
    G.sections B ((ordinalComprehension μ).mapSection (F.lift G f B) a) =
      F.sections B a ≫ f := by
  have h : (F.lift G f B).val ≫ G.map B = F.map B ≫ f :=
    (G.cartesian B).lift_fst _ _ _
  change (a.val ≫ (F.lift G f B).val) ≫ G.map B = (a.val ≫ F.map B) ≫ f
  rw [Category.assoc, h, Category.assoc]

/-- Pull the table of a charted display back from the point. Inverting
the chart comparison restores the original coordinates. -/
noncomputable def ofCharts (D : SmallReedyDisplay pointContext μ)
    (C : OrdinalCharts μ μ D.proj) : OrdinalFamily μ D.total := by
  letI : IsIso C.comparison := C.comparison_isIso
  let restore := inv C.comparison
  let T := RealizedTable.ofCharts D C
  refine {
    U := fun B => T.reindex (pointContextIsTerminal.from B)
    stable := fun g => ?_
    map := fun B => T.property.regular.reindexMap (pointContextIsTerminal.from B) ≫ restore
    cartesian := fun B => ?_
    map_reindex := fun g => ?_ }
  · rfl
  · have h : IsPullback restore T.display.proj (pointContextIsTerminal.from D.total)
        (𝟙 pointContext) := IsPullback.of_horiz_isIso ⟨pointContextIsTerminal.hom_ext _ _⟩
    exact
      (T.display_reindex (pointContextIsTerminal.from B)).paste_horiz h
  · rfl

end OrdinalFamily
end RzkBridge
