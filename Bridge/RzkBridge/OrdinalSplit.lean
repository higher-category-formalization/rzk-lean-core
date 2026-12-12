import RzkBridge.OrdinalGeneric
import Semantics.Comprehension

/-!
# Split comprehension of realized ordinal tables

A context extension consists of the cells of the context paired with labels
below their cuts. Substitution acts on the base cells and fixes the labels,
so identity and composition hold directly on these chosen extensions.
-/

open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {μ : Cardinal.{u}} {Γ Δ : BisimplicialSet.{u}}

/-- Maps of labeled total spaces over the context. -/
def RealizedTable.Hom (A B : RealizedTable μ μ Γ) :=
  { f : A.display.total ⟶ B.display.total // f ≫ B.display.proj = A.display.proj }

/-- Types are realized tables, with both the size bound and the label
bound set to `μ`. Context extension uses the canonical small Reedy display. -/
noncomputable abbrev ordinalSplit (μ : Cardinal.{u}) : Semantics.SplitComprehensionCat where
  Ctx := BisimplicialSet.{u}
  Subst Γ Δ := Γ ⟶ Δ
  idSubst Γ := 𝟙 Γ
  compSubst g f := f ≫ g
  comp_id f := Category.comp_id f
  id_comp f := Category.id_comp f
  comp_assoc f g h := Category.assoc h g f
  Ty Γ := RealizedTable μ μ Γ
  TyHom A B := RealizedTable.Hom A B
  idTyHom A := ⟨𝟙 _, Category.id_comp A.display.proj⟩
  compTyHom g f := ⟨f.val ≫ g.val, by rw [Category.assoc, g.property, f.property]⟩
  reindexTy σ A := A.reindex σ
  reindexTy_id A := A.reindex_id
  reindexTy_comp τ σ A := A.reindex_comp τ σ
  ext _ A := A.display.total
  proj A := A.display.proj

/-- The cartesian square of the canonical display supplies the universal lift. -/
noncomputable def RealizedTable.comprehensionSquare (A : RealizedTable μ μ Δ) (σ : Γ ⟶ Δ) :
    Semantics.ComprehensionSquare (ordinalSplit μ) σ A where
  map := A.property.regular.reindexMap σ
  commutes := (A.display_reindex σ).w
  lift δ f h :=
    let square := A.display_reindex σ
    ⟨square.lift f δ h, square.lift_snd _ _ _, square.lift_fst _ _ _⟩
  lift_unique δ f h g p m := by
    let square := A.display_reindex σ
    exact square.hom_ext (m.trans (square.lift_fst _ _ _).symm)
      (p.trans (square.lift_snd _ _ _).symm)

/-- Substitution is split on labeled cells. Type morphisms act by their
underlying maps of total spaces. -/
noncomputable def ordinalComprehension (μ : Cardinal.{u}) :
    Semantics.Comprehension (ordinalSplit μ) where
  square σ A := A.comprehensionSquare σ
  square_id _ := rfl
  square_comp _ _ _ := rfl
  typeMap f := f.val
  typeMap_proj f := f.property
  typeMap_id _ := rfl
  typeMap_comp _ _ := rfl

end RzkBridge
