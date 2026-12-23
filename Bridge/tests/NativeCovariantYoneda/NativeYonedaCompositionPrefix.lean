import NativeYonedaCompositionSquare
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.Classical.Squares
open NerveRigidity Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev vertexI (i : Fin 2) : I _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i
def meet : I ⊗ I ⟶ I where
  app d := ↾ fun x => SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ((SSet.stdSimplex.asOrderHom x.1) ⊓ (SSet.stdSimplex.asOrderHom x.2)))
  naturality := by intros; rfl
private theorem extI {T : SSet.{u}} {f g : T ⟶ I} (H : ∀ n (x : T _⦋n⦌) i,
    (f.app _ x) i = (g.app _ x) i) : f = g := by
  apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
  apply SSet.stdSimplex.ext; exact H n x
theorem meet_l₀ : leftCylinderEndpoint 0 I ≫ meet = SSet.const (vertexI 0) := by
  apply extI; intro n x i
  change min (0:Fin 2) (x i) = 0
  exact min_eq_left (Fin.zero_le _)
theorem meet_l₁ : leftCylinderEndpoint 1 I ≫ meet = 𝟙 I := by
  apply extI; intro n x i
  change min (1:Fin 2) (x i) = x i
  exact min_eq_right (Fin.le_last _)
theorem meet_r₀ : (I ◁ (SSet.const (vertexI 0) : pt ⟶ I)) ≫ meet = SSet.const (vertexI 0) := by
  apply extI; intro n x i
  change min (x.1 i) (0: Fin 2) = 0
  exact min_eq_right (Fin.zero_le _)
theorem meet_r₁ : (I ◁ (SSet.const (vertexI 1) : pt ⟶ I)) ≫ meet = fst I pt := by
  apply extI; intro n x i
  change min (x.1 i) (1: Fin 2) = x.1 i
  exact min_eq_left (Fin.le_last _)
variable {V : SSet.{u}} (a : V _⦋0⦌)
abbrev H := fixedSourceArrows a
abbrev tgt := fixedSourceArrowsTarget a
abbrev unwrap {T : SSet.{u}} (k : T ⟶ H a) := (fixedSourceArrowsHomEquiv a k).val
def marked : pt ⟶ H a :=
  (fixedSourceArrowsHomEquiv a).symm ⟨SSet.const a,SSet.comp_const _ _⟩
theorem unwrap_marked : unwrap a (marked a) = SSet.const a :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)
variable (g : I ⟶ V) (hg : g.app _ (vertexI 0) = a)
def named : pt ⟶ H a :=
  (fixedSourceArrowsHomEquiv a).symm ⟨fst I pt ≫ g,by
    rw [← Category.assoc,leftCylinderEndpoint,lift_fst,SSet.const_comp,hg]⟩
theorem unwrap_named : unwrap a (named a g hg) = fst I pt ≫ g :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)
def walk : I ⟶ H a :=
  (fixedSourceArrowsHomEquiv a).symm ⟨meet ≫ g, by rw [← Category.assoc,meet_l₀,SSet.const_comp,hg]⟩
theorem unprefix : unwrap a (walk a g hg) = meet ≫ g :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)
theorem prefix_start : (SSet.const (vertexI 0) : pt ⟶ I) ≫ walk a g hg = marked a := by
  apply (fixedSourceArrowsHomEquiv a).injective; apply Subtype.ext
  rw [fixedSourceArrowsHomEquiv_naturality]; change _ ≫ unwrap a (walk a g hg) = unwrap a (marked a)
  rw [unprefix,← Category.assoc,meet_r₀,SSet.const_comp,hg,unwrap_marked]
theorem prefix_finish : (SSet.const (vertexI 1) : pt ⟶ I) ≫ walk a g hg = named a g hg := by
  apply (fixedSourceArrowsHomEquiv a).injective; apply Subtype.ext
  rw [fixedSourceArrowsHomEquiv_naturality]; change _ ≫ unwrap a (walk a g hg) = unwrap a (named a g hg)
  rw [unprefix,← Category.assoc,meet_r₁,unwrap_named]
theorem prefix_over : walk a g hg ≫ tgt a = g := by
  rw [← fixedSourceArrowsHomEquiv_target]; change _ ≫ unwrap a (walk a g hg) = _
  rw [unprefix,← Category.assoc,meet_l₁,Category.id_comp]
end
end NativeYoneda.Staged.Classical.Squares
#print axioms NativeYoneda.Staged.Classical.Squares.prefix_over
