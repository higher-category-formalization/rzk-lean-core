import NativeYonedaCompositionLaw
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.Classical.Columns
open Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev OverMaps {T : SSet.{u}} (a b : T _⦋0⦌) := {f : fixedSourceArrows a ⟶ fixedSourceArrows b //
  f ≫ fixedSourceArrowsTarget b = fixedSourceArrowsTarget a}
def compose {T : SSet.{u}} {a b c : T _⦋0⦌} (f : OverMaps a b) (g : OverMaps b c) : OverMaps a c :=
  ⟨f.val ≫ g.val, by rw [Category.assoc,g.property,f.property]⟩
def rename {T : SSet.{u}} {a b a' b' : T _⦋0⦌} (h : a = a') (k : b = b') (f : OverMaps a b) : OverMaps a' b' := by
  subst a'; subst b'; exact f
theorem rename_comp {T : SSet.{u}} {a b c a' b' c' : T _⦋0⦌}
    (h : a = a') (k : b = b') (l : c = c') (f : OverMaps a b) (g : OverMaps b c) :
    rename h l (compose f g) = compose (rename h k f) (rename k l g) := by subst a'; subst b'; subst c'; rfl
variable {C : Type u} [SmallCategory C]
def apex (a : C) (d : SimplexCategoryᵒᵖ) : (nerve C) _⦋0⦌ :=
  SSet.yonedaEquiv (((pointedColumns (X C) (v a)).obj d).hom)
theorem apex_eq (a : C) (d : SimplexCategoryᵒᵖ) : apex a d = Squares.vert a := by
  change SSet.yonedaEquiv (SSet.const (vertexInColumn (X C) (v a) d) : pt ⟶ _) = _
  rw [SSet.yonedaEquiv_const]; rfl
abbrev NativeMaps (a b : C) := {F : fatRepresentable (X C) (v a) ⟶ fatRepresentable (X C) (v b) //
  F ≫ fatProjection (X C) (v b) = fatProjection (X C) (v a)}
variable {a b c : C}
def raw (d : SimplexCategoryᵒᵖ) (F : NativeMaps a b) : OverMaps (T:=nerve C) (apex a d) (apex b d) where
  val := (horizontalColumnFunctors.obj d).map F.val
  property := by
    exact congrArg (fun p => (horizontalColumnFunctors.obj d).map p) F.property
def column (d : SimplexCategoryᵒᵖ) (F : NativeMaps a b) : Squares.Maps a b :=
  rename (apex_eq a d) (apex_eq b d) (raw d F)
def comp (F : NativeMaps a b) (G : NativeMaps b c) : NativeMaps a c :=
  ⟨F.val ≫ G.val,by rw [Category.assoc,G.property,F.property]⟩
theorem col_comp (d : SimplexCategoryᵒᵖ) (F : NativeMaps a b) (G : NativeMaps b c) :
    column d (comp F G) = Squares.composite (column d F) (column d G) := by
  change rename _ _ (compose (raw d F) (raw d G)) = _
  exact rename_comp (apex_eq a d) (apex_eq b d) (apex_eq c d) _ _
/-- Read the literal identity in *any vertical column*; composing the original
bisimplicial maps over N(C) reverses the ordinary arrow order. -/
theorem eval_comp (d : SimplexCategoryᵒᵖ) (F : NativeMaps a b) (G : NativeMaps b c) :
    Squares.value (column d (comp F G)) = Squares.value (column d G) ≫ Squares.value (column d F) := by
  rw [col_comp,Squares.value_comp]
end
end NativeYoneda.Staged.Classical.Columns
#print axioms NativeYoneda.Staged.Classical.Columns.eval_comp
