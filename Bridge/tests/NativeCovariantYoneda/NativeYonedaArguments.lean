import NativeYonedaFatEvaluation

/-! The argument of a fixed-source Yoneda family with *moving* vertical target.
The telescope slot b : T → X₀ is not replaced by a global point.  The result
is an actual ordered arrow with both faces on the very same map, and the
equivalence is natural in T. This is the geometric input, not a typing rule. -/
open CategoryTheory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace NativeYoneda.Pointed.Arguments
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (X : BisimplicialSet.{u}) (a : Vertex X)
abbrev cmp₀ := (compare X a).app (op ⦋0⦌)
abbrev tgt := (fatProjection X a).app (op ⦋0⦌)
abbrev cap := (covariantRepresentableProjection X a).app (op ⦋0⦌)
abbrev Ar := (fatRepresentable X a).obj (op ⦋0⦌)
abbrev extract := QIM.Geometry.forgetJoin X a 0

def strip : Ar X a ⟶ X.obj (op ⦋1⦌) :=
  let : IsIso (cmp₀ X a) := vertical_zero_iso X a
  inv (cmp₀ X a) ≫ extract X a

theorem cmp_strip : cmp₀ X a ≫ strip X a = extract X a := by
  let : IsIso (cmp₀ X a) := vertical_zero_iso X a
  simp [strip]

theorem cmp_tgt : cmp₀ X a ≫ tgt X a = cap X a :=
  NatTrans.congr_app (compare_over X a) _

theorem strip_source : strip X a ≫ X.δ 1 = SSet.const a := by
  let : IsIso (cmp₀ X a) := vertical_zero_iso X a
  apply (cancel_epi (cmp₀ X a)).1
  rw [← Category.assoc,cmp_strip,← QIM.Geometry.start_eq,QIM.Geometry.forget_start,SSet.comp_const]

theorem strip_target : strip X a ≫ X.δ 0 = tgt X a := by
  let : IsIso (cmp₀ X a) := vertical_zero_iso X a
  apply (cancel_epi (cmp₀ X a)).1
  rw [← Category.assoc,cmp_strip,QIM.Geometry.forget_target,cmp_tgt]

variable {T : SSet.{u}}
abbrev Args (b : T ⟶ X.obj (op ⦋0⦌)) := {f : T ⟶ Ar X a // f ≫ tgt X a = b}
abbrev Edges (b : T ⟶ X.obj (op ⦋0⦌)) :=
  {g : T ⟶ X.obj (op ⦋1⦌) // g ≫ X.δ 1 = SSet.const a ∧ g ≫ X.δ 0 = b}
def rebuild (e : T ⟶ X.obj (op ⦋1⦌)) (h : e ≫ X.δ 1 = SSet.const a) : T ⟶ Ar X a :=
  QIM.Geometry.rebuild X a 0 T e (by rw [QIM.Geometry.start_eq]; exact h) ≫ cmp₀ X a

theorem rebuild_strip (e : T ⟶ X.obj (op ⦋1⦌)) (h : e ≫ X.δ 1 = SSet.const a) :
    rebuild X a e h ≫ strip X a = e := by
  unfold rebuild
  rw [Category.assoc,cmp_strip]
  exact QIM.Geometry.rebuild_forget _ _ _ _ _ _

theorem strip_cancel {f g : T ⟶ Ar X a} (h : f ≫ strip X a = g ≫ strip X a) : f = g := by
  let : IsIso (cmp₀ X a) := vertical_zero_iso X a
  apply (cancel_mono (inv (cmp₀ X a))).1
  apply QIM.Geometry.cancel_forget X a 0
  simpa only [Category.assoc,strip] using h

def edgeEquiv (b : T ⟶ X.obj (op ⦋0⦌)) : Args X a b ≃ Edges X a b where
  toFun f := ⟨f.val ≫ strip X a, by rw [Category.assoc,strip_source,SSet.comp_const], by rw [Category.assoc,strip_target,f.property]⟩
  invFun e := ⟨rebuild X a e.val e.property.1, by rw [← strip_target,← Category.assoc,rebuild_strip,e.property.2]⟩
  left_inv f := by
    apply Subtype.ext
    apply strip_cancel X a
    apply rebuild_strip
    change (f.val ≫ strip X a) ≫ X.δ 1 = SSet.const a
    rw [Category.assoc,strip_source,SSet.comp_const]
  right_inv e := by
    apply Subtype.ext
    exact rebuild_strip X a e.val e.property.1

theorem restrict_edge {L : SSet.{u}} (b : T ⟶ X.obj (op ⦋0⦌)) (f : Args X a b) (r : L ⟶ T) :
    (edgeEquiv X a (r ≫ b) ⟨r ≫ f.val,by rw [Category.assoc,f.property]⟩).val =
      r ≫ (edgeEquiv X a b f).val := by
  exact Category.assoc r f.val _

/-- Under the same argument chart the actual marked constant cylinder, not
just an abstract identity in a homotopy category, is the horizontal degeneracy. -/
theorem read_mark :
    verticalPoint (fatMarkMap X a) ≫ strip X a =
      (SSet.const a : pt.{u} ⟶ _) ≫ X.σ 0 := by
  rw [← compare_marked,← verticalPoint_comp,Category.assoc]
  change verticalPoint (covariantRepresentableIdentityMap X a) ≫ cmp₀ X a ≫ strip X a = _
  rw [cmp_strip]
  have h := QIN.identity X a
  rw [Category.assoc,QIN.actual_edge,← Category.assoc (covariantYonedaEvaluation _ _) _ _,
    ← Category.assoc,covariantYonedaEvaluation_identity] at h
  exact h

theorem constant_argument (K : SSet.{u}) :
    ((SSet.stdSimplex.isTerminalObj₀.from K) ≫ verticalPoint (fatMarkMap X a)) ≫ strip X a =
      (SSet.const a : K ⟶ _) ≫ X.σ 0 := by
  rw [Category.assoc,read_mark,← Category.assoc,SSet.comp_const]

open CartesianMonoidalCategory
/-- The value of φ at an independently given moving target and a single
oriented arrow with its two prescribed faces. The output belongs over b. -/
def applyAt {E : BisimplicialSet.{u}} (p : E ⟶ X)
    (φ : T ⟶ verticalSliceMappingSpace p (fatProjection X a)) {b : T ⟶ X.obj (op ⦋0⦌)}
    (e : Edges X a b) : {u : T ⟶ E.obj (op ⦋0⦌) // u ≫ p.app (op ⦋0⦌) = b} := by
  let f := (edgeEquiv X a b).symm e
  let S := (verticalSliceMappingSpaceHomEquiv p _ T) φ
  refine ⟨lift f.val (𝟙 T) ≫ S.val.app (op ⦋0⦌),?_⟩
  have h := NatTrans.congr_app S.property (op ⦋0⦌)
  change S.val.app _ ≫ p.app _ = fst _ T ≫ tgt X a at h
  rw [Category.assoc,h,← Category.assoc,lift_fst]
  exact f.property

def idArg (K : SSet.{u}) : Args X a (SSet.const a : K ⟶ _) :=
  ⟨SSet.stdSimplex.isTerminalObj₀.from K ≫ verticalPoint (fatMarkMap X a),by
    change (_ ≫ verticalPoint _) ≫ (fatProjection X a).app _ = _
    rw [Category.assoc,verticalPoint_comp,fat_mark_projection,SSet.comp_const]⟩

def idEdge (K : SSet.{u}) : Edges X a (SSet.const a : K ⟶ _) :=
  edgeEquiv X a _ (idArg X a K)

theorem idEdge_map (K : SSet.{u}) :
    (idEdge X a K).val = (SSet.const a : K ⟶ _) ≫ X.σ 0 := constant_argument X a K

theorem mark_coordinate (K : SSet.{u}) :
    (vertexObjectIsTerminal.from (verticalParameter K) ≫ fatMarkMap X a).app (op ⦋0⦌) =
      (idArg X a K).val := by
  change _ ≫ _ = _ ≫ verticalPointIso.hom ≫ _
  rw [← Category.assoc]
  congr 1
  exact (SSet.stdSimplex.isTerminalObj₀.ofIso verticalPointIso).hom_ext _ _

/-- The literal geometric dependent evaluation (φ, a, horizontal degeneracy of a)
equals the component of the very map for which the all-base theorem was proved. -/
theorem apply_identity {E : BisimplicialSet.{u}} (p : E ⟶ X)
    (φ : T ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    (applyAt X a p φ (idEdge X a T)).val = (φ ≫ fatEvaluation p a) ≫ pullback.fst _ _ := by
  rw [← fatRead]
  change lift (((edgeEquiv X a _).symm (edgeEquiv X a _ (idArg X a T))).val) _ ≫ _ = _
  rw [Equiv.symm_apply_apply]
  let S := ((verticalSliceMappingSpaceHomEquiv p _ T) φ).val
  exact congrArg (fun z : T ⟶ Ar X a => lift z (𝟙 T) ≫ S.app (op ⦋0⦌)) (mark_coordinate X a T).symm

end
end NativeYoneda.Pointed.Arguments
#print axioms NativeYoneda.Pointed.Arguments.edgeEquiv
#print axioms NativeYoneda.Pointed.Arguments.restrict_edge
#print axioms NativeYoneda.Pointed.Arguments.constant_argument
#print axioms NativeYoneda.Pointed.Arguments.apply_identity
