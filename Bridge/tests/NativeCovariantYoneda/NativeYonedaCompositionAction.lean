import NativeYonedaCompositionPrefix
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.Classical.Squares
open NerveRigidity Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : SSet.{u}}
abbrev singleton (n : ℕ) : pt _⦋n⦌ := ct n (0 : Fin 1)
def read (a : V _⦋0⦌) (w : pt ⟶ H a) : V _⦋1⦌ :=
  (unwrap a w).app _ (gen 1,singleton 1)
theorem named_read {a : V _⦋0⦌} (g : I ⟶ V) (hg : g.app _ (vertexI 0) = a) :
    read a (named a g hg) = g.app _ (gen 1) := by
  unfold read; rw [unwrap_named]; rfl
theorem read_injective (a : V _⦋0⦌) : Function.Injective (read a) := by
  intro f g h
  let j : I ⟶ I ⊗ pt := lift (𝟙 I) (SSet.stdSimplex.isTerminalObj₀.from _)
  let π := fst I pt
  have w : π ≫ j = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,Category.comp_id,Category.id_comp]
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  have e : j ≫ unwrap a f = j ≫ unwrap a g := by
    apply SSet.yonedaEquiv.injective; exact h
  apply (fixedSourceArrowsHomEquiv a).injective; apply Subtype.ext
  change unwrap a f = unwrap a g
  calc
    _ = π ≫ (j ≫ unwrap a f) := by rw [← Category.assoc,w,Category.id_comp]
    _ = π ≫ (j ≫ unwrap a g) := congrArg _ e
    _ = _ := by rw [← Category.assoc,w,Category.id_comp]
variable {C : Type u} [SmallCategory C]
abbrev vert (a : C) := (nerveEquiv.symm a : (nerve C) _⦋0⦌)
def arrowMap {a b : C} (f : a ⟶ b) : I ⟶ nerve C := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
theorem arrow_full {a b : C} (f : a ⟶ b) : (arrowMap f).app _ (gen 1) = ComposableArrows.mk₁ f := by
  change SSet.yonedaEquiv (arrowMap f) = _
  exact SSet.yonedaEquiv.apply_symm_apply _
theorem arrow_src {a b : C} (f : a ⟶ b) : (arrowMap f).app _ (vertexI 0) = vert a := by
  have e := (arrowMap f).naturality_apply (SimplexCategory.δ (1:Fin 2)).op (gen 1)
  have q : I.{u}.δ 1 (gen 1) = vertexI 0 := by apply SSet.stdSimplex.objEquiv.injective; decide
  change (arrowMap f).app _ (I.δ 1 (gen 1)) = (nerve C).δ 1 ((arrowMap f).app _ (gen 1)) at e
  rw [q,arrow_full] at e; exact e.trans (nerve.edgeMk f).src_eq
theorem arrow_tgt {a b : C} (f : a ⟶ b) : (arrowMap f).app _ (vertexI 1) = vert b := by
  have e := (arrowMap f).naturality_apply (SimplexCategory.δ (0:Fin 2)).op (gen 1)
  have q : I.{u}.δ 0 (gen 1) = vertexI 1 := by apply SSet.stdSimplex.objEquiv.injective; decide
  change (arrowMap f).app _ (I.δ 0 (gen 1)) = (nerve C).δ 0 ((arrowMap f).app _ (gen 1)) at e
  rw [q,arrow_full] at e; exact e.trans (nerve.edgeMk f).tgt_eq
abbrev label {a b : C} (f : a ⟶ b) := named (vert a) (arrowMap f) (arrow_src f)
theorem read_label {a b : C} (f : a ⟶ b) : read (V:=nerve C) (vert a) (label f) = ComposableArrows.mk₁ f :=
  (named_read _ _).trans (arrow_full f)
theorem marked_id (a : C) : marked (V:=nerve C) (vert a) = label (𝟙 a) := by
  apply read_injective
  rw [read_label]
  change (unwrap (V:=nerve C) (vert a) _).app _ _ = _
  rw [unwrap_marked]; exact nerve.σ_zero_nerveEquiv_symm a

theorem read_param (a : V _⦋0⦌) (q : I ⟶ H a) (i : Fin 2) :
    read a ((SSet.const (vertexI i) : pt ⟶ I) ≫ q) = (unwrap a q).app _ (gen 1,ct 1 i) := by
  unfold read unwrap; rw [fixedSourceArrowsHomEquiv_naturality]; rfl
theorem constant_one (a : V _⦋0⦌) {T : SSet.{u}} (x : T _⦋1⦌) :
    (SSet.const (X:=T) a).app _ x = V.σ 0 a := by
  change V.map (⦋1⦌.const ⦋0⦌ 0).op a = V.map (SimplexCategory.σ (0:Fin 1)).op a
  rw [Subsingleton.elim (⦋1⦌.const ⦋0⦌ 0) (SimplexCategory.σ 0)]
theorem constant_zero (a : V _⦋0⦌) {T : SSet.{u}} (x : T _⦋0⦌) :
    (SSet.const (X:=T) a).app _ x = a := by
  change V.map (⦋0⦌.const ⦋0⦌ 0).op a = a
  simp [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _)]
theorem left_read (a : V _⦋0⦌) (q : I ⟶ H a) :
    (unwrap a q).app _ left = V.σ 0 a := by
  have e := (fixedSourceArrowsHomEquiv a q).property
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e _) (gen 1)).trans (constant_one a _)
theorem right_read (a : V _⦋0⦌) (q : I ⟶ H a) :
    (unwrap a q).app _ right = (q ≫ tgt a).app _ (gen 1) := by
  have e := fixedSourceArrowsHomEquiv_target a q
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) (gen 1)
set_option maxHeartbeats 400000 in
/-- The commuting-square law is extracted from the image by F of the
specific prefix ending at g, not postulated as a law for a proxy mapping space. -/
theorem action {b a z : C} (F : H (V:=nerve C) (vert a) ⟶ H (V:=nerve C) (vert b)) (over : F ≫ tgt (V:=nerve C) (vert b) = tgt (V:=nerve C) (vert a))
    (g : a ⟶ z) (h : b ⟶ a) (k : b ⟶ z)
    (source : read (V:=nerve C) (vert b) (marked (V:=nerve C) (vert a) ≫ F) = ComposableArrows.mk₁ h)
    (target : read (V:=nerve C) (vert b) (label g ≫ F) = ComposableArrows.mk₁ k) : h ≫ g = k := by
  let w := walk (vert a) (arrowMap g) (arrow_src g)
  let q := w ≫ F
  let P := unwrap (V:=nerve C) (vert b) q
  have bot : P.app _ bottom = ComposableArrows.mk₁ h := by
    rw [← read_param]
    change read _ (_ ≫ w ≫ F) = _
    rw [← Category.assoc,prefix_start]; exact source
  have tp : P.app _ top = ComposableArrows.mk₁ k := by
    rw [← read_param]
    change read _ (_ ≫ w ≫ F) = _
    rw [← Category.assoc,prefix_finish]; exact target
  have l : P.app _ left = ComposableArrows.mk₁ (𝟙 b) :=
    (left_read (V:=nerve C) (vert b) q).trans (nerve.σ_zero_nerveEquiv_symm b)
  have r : P.app _ right = ComposableArrows.mk₁ g := by
    have e : q ≫ tgt (V:=nerve C) (vert b) = arrowMap g := by
      change (w ≫ F) ≫ _ = _
      rw [Category.assoc,over]; exact prefix_over _ _ _
    calc
      _ = (q ≫ tgt (V:=nerve C) (vert b)).app _ (gen 1) := right_read _ q
      _ = (arrowMap g).app _ (gen 1) := ConcreteCategory.congr_hom (NatTrans.congr_app e _) (gen 1)
      _ = _ := arrow_full g
  exact (paste P h g (𝟙 b) k bot r l tp).trans (Category.id_comp k)
end
end NativeYoneda.Staged.Classical.Squares
#print axioms NativeYoneda.Staged.Classical.Squares.action
