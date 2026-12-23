import NativeYonedaCompositionAction
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.Classical.Squares
open NerveRigidity Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [SmallCategory C]
theorem label_target {a z : C} (g : a ⟶ z) : label g ≫ tgt (V:=nerve C) (vert a) = SSet.const (vert z) := by
  rw [← fixedSourceArrowsHomEquiv_target]
  change _ ≫ unwrap _ (named _ _ _) = _
  rw [unwrap_named,← Category.assoc,leftCylinderEndpoint,lift_fst,SSet.const_comp,arrow_tgt]
private theorem srcC : (I.{u} ⊗ pt).δ 1 (gen 1,singleton 1) =
    (leftCylinderEndpoint 0 pt).app (op ⦋0⦌) (singleton 0) := by
  apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;> decide
private theorem tgtC : (I.{u} ⊗ pt).δ 0 (gen 1,singleton 1) =
    (leftCylinderEndpoint 1 pt).app (op ⦋0⦌) (singleton 0) := by
  apply Prod.ext <;> apply SSet.stdSimplex.objEquiv.injective <;> decide
set_option maxHeartbeats 550000 in
def unpackEdge {b z : C} (w : pt ⟶ H (V:=nerve C) (vert b)) (hw : w ≫ tgt (V:=nerve C) (vert b) = SSet.const (vert z)) :
    (nerve C).Edge (vert b) (vert z) where
  edge := read (V:=nerve C) (vert b) w
  src_eq := by
    let P := unwrap (V:=nerve C) (vert b) w
    have e := P.naturality_apply (SimplexCategory.δ (1:Fin 2)).op ((gen 1,singleton 1) : (I.{u} ⊗ pt) _⦋1⦌)
    change P.app _ ((I ⊗ pt).δ 1 (gen 1,singleton 1)) = (nerve C).δ 1 (read (V:=nerve C) (vert b) w) at e
    rw [srcC] at e
    have h := (fixedSourceArrowsHomEquiv (X:=nerve C) (vert b) w).property
    exact e.symm.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app h _) (singleton 0)).trans (constant_zero (V:=nerve C) (vert b) (singleton 0)))
  tgt_eq := by
    let P := unwrap (V:=nerve C) (vert b) w
    have e := P.naturality_apply (SimplexCategory.δ (0:Fin 2)).op ((gen 1,singleton 1) : (I.{u} ⊗ pt) _⦋1⦌)
    change P.app _ ((I ⊗ pt).δ 0 (gen 1,singleton 1)) = (nerve C).δ 0 (read (V:=nerve C) (vert b) w) at e
    rw [tgtC] at e
    have h := (fixedSourceArrowsHomEquiv_target (X:=nerve C) (vert b) w).trans hw
    exact e.symm.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app h _) (singleton 0)).trans (constant_zero (V:=nerve C) (vert z) (singleton 0)))
def extract {b z : C} (w : pt ⟶ H (V:=nerve C) (vert b)) (hw : w ≫ tgt (V:=nerve C) (vert b) = SSet.const (vert z)) : b ⟶ z :=
  nerve.homEquiv (unpackEdge w hw)
theorem extract_spec {b z : C} (w : pt ⟶ H (V:=nerve C) (vert b)) (hw : w ≫ tgt (V:=nerve C) (vert b) = SSet.const (vert z)) :
    read (V:=nerve C) (vert b) w = ComposableArrows.mk₁ (extract w hw) :=
  (congrArg SSet.Edge.edge (nerve.homEquiv.symm_apply_apply (unpackEdge w hw))).symm

abbrev Maps (a b : C) := {F : H (V:=nerve C) (vert a) ⟶ H (V:=nerve C) (vert b) // F ≫ tgt (V:=nerve C) (vert b) = tgt (V:=nerve C) (vert a)}
variable {a b c z : C}
theorem out_target (F : Maps a b) (g : a ⟶ z) : (label g ≫ F.val) ≫ tgt (V:=nerve C) (vert b) = SSet.const (vert z) := by
  rw [Category.assoc,F.property,label_target]
def value (F : Maps a b) : b ⟶ a := extract (label (𝟙 a) ≫ F.val) (out_target F (𝟙 a))
theorem prior (F : Maps a b) : read (V:=nerve C) (vert b) (marked (V:=nerve C) (vert a) ≫ F.val) = ComposableArrows.mk₁ (value F) := by
  rw [marked_id]; exact extract_spec _ _
/-- On every named ordinary edge, the actual map of fixed-source objects
is precomposition by its identity value, including noninvertible edges. -/
theorem acts (F : Maps a b) (g : a ⟶ z) : label g ≫ F.val = label (value F ≫ g) := by
  let k := extract _ (out_target F g)
  have ek : read (V:=nerve C) (vert b) (label g ≫ F.val) = ComposableArrows.mk₁ k := extract_spec _ _
  have e := action F.val F.property g _ k (prior F) ek
  apply read_injective; rw [read_label,e]; exact ek
def composite (F : Maps a b) (G : Maps b c) : Maps a c :=
  ⟨F.val ≫ G.val,by rw [Category.assoc,G.property,F.property]⟩
theorem value_comp (F : Maps a b) (G : Maps b c) :
    value (composite F G) = value G ≫ value F := by
  have h := prior (composite F G)
  change read (V:=nerve C) (vert c) (marked (V:=nerve C) (vert a) ≫ F.val ≫ G.val) = _ at h
  rw [marked_id,← Category.assoc,acts,Category.comp_id,acts,read_label] at h
  rw [← Arrow.mk_inj]
  exact ComposableArrows.arrowEquiv.symm.injective h.symm
end
end NativeYoneda.Staged.Classical.Squares
#print axioms NativeYoneda.Staged.Classical.Squares.acts
#print axioms NativeYoneda.Staged.Classical.Squares.value_comp
