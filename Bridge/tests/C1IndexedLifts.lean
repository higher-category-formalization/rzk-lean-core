import RzkBridge.C1IndexedRelativeUnion
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
open CategoryTheory Limits Opposite HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial SSet.modelCategoryQuillen
namespace IndexedSectionRegression
noncomputable section
private abbrev zero := op ⦋0⦌
private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  SimplicialObject.const (Type 0) ⋙ SimplicialObject.const SSet.{0}

-- Reuse the constant-display proof from Core tests/ReedyProduct.lean.
private theorem discreteReedy {A B : Type} (f : A ⟶ B) :
    IsReedyFibration (discrete.map f) := by
  apply (isReedyFibration_iff_relativeHorizontalRestriction_boundary _).mpr
  intro n
  let C := SimplicialObject.const (Type 0)
  let i := (SSet.boundary.{0} n).ι
  let a := (horizontalWeightedLimitMap (discrete.map f) (SSet.boundary n)).app zero
  let b := (horizontalRestriction (constantDiscrete B) i).app zero
  let sq := (IsPullback.of_hasPullback a b).map C
  change IsPullback _ _ (horizontalWeightedLimitMap (discrete.map f) (SSet.boundary n))
    (horizontalRestriction (constantDiscrete B) i) at sq
  let e := sq.isoPullback
  rw [SSet.modelCategoryQuillen.fibration_iff, ← SSet.modelCategoryQuillen.J.rlp.cancel_right_of_respectsIso _ e.inv]
  apply (SSet.modelCategoryQuillen.fibration_iff _).mp
  let g := (relativeHorizontalRestriction (discrete.map f) i ≫ e.inv).app zero
  have h : relativeHorizontalRestriction (discrete.map f) i ≫ e.inv = C.map g := by
    ext m z
    let v : m ⟶ zero := (SimplexCategory.const ⦋0⦌ m.unop 0).op
    have hn := (relativeHorizontalRestriction (discrete.map f) i ≫ e.inv).naturality_apply v z
    exact hn.symm
  rw [h]
  exact SSet.fibration_of_const _

private abbrev P : Type := Unit
private abbrev X : WalkingParallelPair ⥤ Type :=
  parallelPair (↾fun (_ : P) => false) (↾fun (_ : P) => true)
private abbrev Y := (Functor.const WalkingParallelPair).obj P
private abbrev E := X ⋙ discrete
private abbrev W := Y ⋙ discrete
private def p : X ⟶ Y where
  app _ := ↾fun _ => ()
  naturality _ _ _ := by ext; rfl
private abbrev q : E ⟶ W := Functor.whiskerRight p discrete

theorem fiberReedy (c : WalkingParallelPair) : IsReedyFibration (q.app c) := discreteReedy _
theorem fiberSplit (c : WalkingParallelPair) : ∃ s : W.obj c ⟶ E.obj c, s ≫ q.app c = 𝟙 _ := by
  cases c with
  | zero => exact ⟨discrete.map (𝟙 P), rfl⟩
  | one => exact ⟨discrete.map (↾fun (_ : P) => false), rfl⟩

/-- There is not even a natural map W → E, let alone a natural section.
Its component at one would have to take the sole vertex to both false and true. -/
theorem noNaturalMap (s : W ⟶ E) : False := by
  let read := fun (k : W.obj .zero ⟶ E.obj .one) => ((k.app zero).app zero) ()
  have h₀ := congrArg read (s.naturality WalkingParallelPairHom.left)
  have h₁ := congrArg read (s.naturality WalkingParallelPairHom.right)
  change ((s.app .one).app zero).app zero () = false at h₀
  change ((s.app .one).app zero).app zero () = true at h₁
  exact Bool.false_ne_true (h₀.symm.trans h₁)


-- Empty face AND old probe, with the relative square still taken from C1Guard.
open RzkBridge.C1MarkedTest.Restrict RzkBridge.C1Guard
private abbrev F := ((Functor.const WalkingParallelPair).obj Empty) ⋙ discrete
private def fromEmpty (Z : WalkingParallelPair ⥤ Type) :
    (Functor.const WalkingParallelPair).obj Empty ⟶ Z where
  app c := ↾fun e => nomatch e
  naturality _ _ _ := by ext e; cases e
private abbrev j : F ⟶ W := Functor.whiskerRight (fromEmpty Y) discrete
private abbrev old : F ⟶ E := Functor.whiskerRight (fromEmpty X) discrete
private theorem empty_ext (c : WalkingParallelPair) {B : BisimplicialSet.{0}} (g h : F.obj c ⟶ B) :
    g = h := by
  ext m n e
  cases e
private instance (c : WalkingParallelPair) : Mono (j.app c) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ =>
    (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun e => nomatch e

private noncomputable def D : Prescription j j q := by
  have ov : old ≫ q = j := by apply NatTrans.ext; funext c; exact empty_ext c _ _
  let a (c : WalkingParallelPair) : TypedBoundary (j.app c) (q.app c) :=
    ⟨old.app c, NatTrans.congr_app ov c⟩
  let w (c : WalkingParallelPair) : SmallReedyDisplay.Over (q.app c) (j.app c ≫ 𝟙 _) :=
    ⟨old.app c, empty_ext c _ _⟩
  have ag (c : WalkingParallelPair) : (a c).Agrees (w c) := by
    intro B k e eq
    have same : k = e := (cancel_mono (j.app c)).mp (by simpa using eq)
    rw [same]
  exact { face := old, over := ov, atFace := a, face_eq := fun _ => rfl, old := old,
          sectionAt := fun c => ((a c).sections _).symm ⟨w c, ag c⟩,
          old_eq := fun c => congrArg (fun s => s.val.val)
            (((a c).sections _).apply_symm_apply ⟨w c, ag c⟩) }

/-- For the same compatible prescription, every genuine pointwise relative
square has a lift, but there is no single natural solution to these squares. -/
theorem pointwise_not_natural :
    (∀ c, (relativeTest (D.atFace c) (D.sectionAt c)).HasLift) ∧ ¬ Nonempty (Solution D) := by
  refine ⟨?_, fun ⟨s⟩ => noNaturalMap s.value⟩
  intro c
  obtain ⟨g, hg⟩ := fiberSplit c
  refine CommSq.HasLift.mk' ⟨g, ?_, hg⟩
  apply pushout.hom_ext
  · rw [relativeInclusion, pushout.inl_desc_assoc, prescribedMap, pushout.inl_desc]
    exact empty_ext c _ _
  · rw [relativeInclusion, pushout.inr_desc_assoc, prescribedMap, pushout.inr_desc]
    have leg : pullback.snd (j.app c) (𝟙 (W.obj c)) = pullback.fst (j.app c) (𝟙 _) ≫ j.app c := by
      simpa using (pullback.condition (f := j.app c) (g := 𝟙 (W.obj c))).symm
    rw [leg, Category.assoc, empty_ext c (j.app c ≫ g) (D.atFace c).val]

-- This actual global union fails the projective criterion.
theorem notProjective : ¬ projectiveL (unionMap j j) := by
  intro hp
  exact pointwise_not_natural.2 (allUnmarked_of_projective j j hp E q fiberReedy D)

#print axioms RzkBridge.C1MarkedTest.Restrict.mapEdge
#print axioms RzkBridge.C1MarkedTest.Restrict.leastImage
#print axioms RzkBridge.C1MarkedTest.Restrict.leastSystem_le_iff
#print axioms RzkBridge.C1MarkedTest.Restrict.allMarked_iff
#print axioms RzkBridge.C1MarkedTest.Restrict.projectiveFree
#print axioms RzkBridge.C1MarkedTest.Restrict.projectiveAttach
#print axioms RzkBridge.C1MarkedTest.Restrict.relativeHasLift_iff
#print axioms RzkBridge.C1MarkedTest.Restrict.allUnmarked_iff_projective
#print axioms notProjective
#print axioms fiberReedy
#print axioms fiberSplit
#print axioms noNaturalMap
#print axioms pointwise_not_natural
end
end IndexedSectionRegression
