import RzkBridge.C1IndexedLifts
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks

/-!
# A global relative union for the indexed lifting criterion
For small indices, the global LLP against componentwise Reedy arrows
is exactly coherent unmarked solvability; this class is not claimed
to consist of all componentwise column-anodyne inclusions. Free-cell
attachments give a sufficient test without a functorial choice of fillers.
-/

open CategoryTheory Limits Opposite LeanFormalizations.CompleteSegalSpaces
open RzkBridge RzkBridge.C1Guard
namespace RzkBridge.C1MarkedTest.Restrict
universe u
variable {I : Type u} [SmallCategory I]
abbrev reedyRows : MorphismProperty (I ⥤ BisimplicialSet.{u}) :=
  fun _ _ q => ∀ c, IsReedyFibration (q.app c)
abbrev projectiveL {A B : I ⥤ BisimplicialSet.{u}} (k : A ⟶ B) := (reedyRows (I := I)).llp k

/-- Free cells (copowers indexed by hom(c,-)) lift naturally by adjunction;
no claim that *pointwise* anodyne implies this class. -/
theorem projectiveFree {A B : BisimplicialSet.{u}} (g : A ⟶ B) (hg : ColumnAnodyne g) (c : I) :
    projectiveL ((evaluationLeftAdjoint _ c).map g) := by
  intro E W q hq
  exact ((evaluationAdjunctionRight _ c).hasLiftingProperty_iff g q).2
    (C1ReedyLift.lifting hg (hq c))

theorem projectiveAttach {A B U W : I ⥤ BisimplicialSet.{u}} (k : A ⟶ B) (t : A ⟶ U)
    (s : B ⟶ W) (v : U ⟶ W) (sq : IsPushout t k v s) (hk : projectiveL k) :
    projectiveL v := (reedyRows (I := I)).llp.of_isPushout sq hk

variable {K V W E : I ⥤ BisimplicialSet.{u}} (j : K ⟶ W) (i : V ⟶ W)
noncomputable abbrev unionMap :
    pushout (pullback.fst i j) (pullback.snd i j) ⟶ W :=
  pushout.desc i j pullback.condition
variable [∀ c, Mono (j.app c)] {q : E ⟶ W} (D : Prescription j i q)

private theorem agrees_on_meet : pullback.fst i j ≫ D.old = pullback.snd i j ≫ D.face := by
  apply NatTrans.ext; funext c
  rw [NatTrans.comp_app, NatTrans.comp_app, ← D.old_eq c, ← D.face_eq c]
  apply (D.atFace c).underlying_agrees (D.sectionAt c)
  simpa only [NatTrans.comp_app, Category.comp_id] using NatTrans.congr_app (pullback.condition (f := i) (g := j)) c

noncomputable abbrev topMap :
    pushout (pullback.fst i j) (pullback.snd i j) ⟶ E :=
  pushout.desc D.old D.face (agrees_on_meet j i D)

private theorem old_over : D.old ≫ q = i := by
  apply NatTrans.ext; funext c
  rw [NatTrans.comp_app, ← D.old_eq c]
  simpa only [Category.comp_id] using ((D.atFace c).underlying (D.sectionAt c)).property

theorem globalSquare : CommSq (topMap j i D) (unionMap j i) q (𝟙 W) := by
  constructor
  apply pushout.hom_ext
  · simp only [topMap, unionMap, pushout.inl_desc_assoc, Category.comp_id, old_over j i D, pushout.inl_desc]
  · simp only [topMap, unionMap, pushout.inr_desc_assoc, Category.comp_id, D.over, pushout.inr_desc]

/-- Filler of the global square supplies the SAME natural value to every real
C1 relative test, retaining its prescribed face, old value and projection. -/
private def solutionOfLift (e : (globalSquare j i D).LiftStruct) : Solution D := by
  have ho : i ≫ e.l = D.old := by
    simpa only [unionMap, topMap, Category.assoc, pushout.inl_desc_assoc, pushout.inl_desc]
      using congrArg (pushout.inl _ _ ≫ ·) e.fac_left
  have hf : j ≫ e.l = D.face := by
    simpa only [unionMap, topMap, Category.assoc, pushout.inr_desc_assoc, pushout.inr_desc]
      using congrArg (pushout.inr _ _ ≫ ·) e.fac_left
  refine ⟨e.l, fun c => ⟨e.l.app c, ?_, NatTrans.congr_app e.fac_right c⟩, fun c => rfl⟩
  apply pushout.hom_ext
  · rw [relativeInclusion, pushout.inl_desc_assoc, prescribedMap, pushout.inl_desc, D.old_eq]
    exact NatTrans.congr_app ho c
  · rw [relativeInclusion, pushout.inr_desc_assoc, prescribedMap, pushout.inr_desc]
    have leg : pullback.snd (j.app c) (𝟙 (W.obj c)) = pullback.fst (j.app c) (𝟙 _) ≫ j.app c := by
      simpa using (pullback.condition (f := j.app c) (g := 𝟙 (W.obj c))).symm
    rw [leg, Category.assoc, D.face_eq]
    exact congrArg (pullback.fst (j.app c) (𝟙 _) ≫ ·) (NatTrans.congr_app hf c)

private theorem Solution.face_fac (s : Solution D) (c : I) :
    j.app c ≫ s.value.app c = D.face.app c := by
  rw [← s.val_eq c, ← D.face_eq c]
  let b := s.liftAt c
  let v := pullback.lift (𝟙 (K.obj c)) (j.app c)
    (show 𝟙 _ ≫ j.app c = j.app c ≫ 𝟙 _ by simp)
  have hx := congrArg (pushout.inr _ _ ≫ ·) b.fac_left
  have h : pullback.snd (j.app c) (𝟙 _) ≫ b.l =
      pullback.fst (j.app c) (𝟙 _) ≫ (D.atFace c).val := by
    simpa only [Category.assoc, relativeInclusion, prescribedMap, pushout.inr_desc_assoc,
      pushout.inr_desc] using hx
  simpa only [v, pullback.lift_snd_assoc, pullback.lift_fst_assoc, Category.id_comp]
    using congrArg (v ≫ ·) h

theorem relativeHasLift_iff : (globalSquare j i D).HasLift ↔ Nonempty (Solution D) := by
  constructor
  · intro H
    obtain ⟨e⟩ := H.exists_lift
    exact ⟨solutionOfLift j i D e⟩
  · rintro ⟨s⟩
    apply CommSq.HasLift.mk'
    refine ⟨s.value, ?_, ?_⟩
    · apply pushout.hom_ext
      · rw [unionMap, pushout.inl_desc_assoc, topMap, pushout.inl_desc]
        apply NatTrans.ext; funext c
        exact s.old_fac c
      · rw [unionMap, pushout.inr_desc_assoc, topMap, pushout.inr_desc]
        apply NatTrans.ext; funext c
        exact Solution.face_fac j i D s c
    · apply NatTrans.ext; funext c
      simpa only [NatTrans.comp_app, NatTrans.id_app, ← s.val_eq c] using (s.liftAt c).fac_right

/-- Check the correct projective class on the global relative union to
supply the missing unmarked hypothesis of allMarked_iff. -/
theorem allUnmarked_of_projective (hp : projectiveL (unionMap j i)) : AllUnmarked j i := by
  intro E q hq D
  obtain ⟨e⟩ := ((hp q hq).sq_hasLift (globalSquare j i D)).exists_lift
  exact ⟨solutionOfLift j i D e⟩
end RzkBridge.C1MarkedTest.Restrict

open CategoryTheory Limits Opposite LeanFormalizations.CompleteSegalSpaces
open RzkBridge RzkBridge.C1Guard
namespace RzkBridge.C1MarkedTest.Restrict
universe u
variable {I : Type u} [SmallCategory I] {K V W E Z : I ⥤ BisimplicialSet.{u}}
variable (j : K ⟶ W) (i : V ⟶ W)
private noncomputable abbrev U := pushout (pullback.fst i j) (pullback.snd i j)
private noncomputable abbrev left : V ⟶ U j i := pushout.inl _ _
private noncomputable abbrev right : K ⟶ U j i := pushout.inr _ _
variable {q : E ⟶ W} (y : U j i ⟶ E) (hy : y ≫ q = unionMap j i)

private theorem leftOver (hy : y ≫ q = unionMap j i) : (left j i ≫ y) ≫ q = i := by
  simp only [Category.assoc, hy, left, unionMap, pushout.inl_desc]
private theorem rightOver (hy : y ≫ q = unionMap j i) : (right j i ≫ y) ≫ q = j := by
  simp only [Category.assoc, hy, right, unionMap, pushout.inr_desc]

variable [∀ c, Mono (j.app c)]

/-- Recover arbitrary typed natural data from a map out of the global relative
union: its restrictions agree on the ACTUAL pointwise pullback by evaluation. -/
private noncomputable def dataOfTop (hy : y ≫ q = unionMap j i) : Prescription j i q := by
  let F := right j i ≫ y
  let O := left j i ≫ y
  let a (c : I) : TypedBoundary (j.app c) (q.app c) := ⟨F.app c, NatTrans.congr_app (rightOver j i y hy) c⟩
  let old (c : I) : SmallReedyDisplay.Over (q.app c) (i.app c ≫ 𝟙 _) :=
    ⟨O.app c, by simpa only [O, NatTrans.comp_app, Category.comp_id] using NatTrans.congr_app (leftOver j i y hy) c⟩
  have compat : pullback.fst i j ≫ O = pullback.snd i j ≫ F := pushout.condition_assoc y
  have agrees (c : I) : (a c).Agrees (old c) := by
    intro B b u eq
    let meet := (IsPullback.of_hasPullback i j).app c
    have comm : b ≫ i.app c = u ≫ j.app c := by simpa using eq
    let r := meet.lift b u comm
    have r₁ : r ≫ (pullback.fst i j).app c = b := meet.lift_fst _ _ _
    have r₂ : r ≫ (pullback.snd i j).app c = u := meet.lift_snd _ _ _
    change b ≫ O.app c = u ≫ F.app c
    rw [← r₁, ← r₂, Category.assoc, Category.assoc, ← NatTrans.comp_app, compat, NatTrans.comp_app]
  exact { face := F, over := rightOver j i y hy, atFace := a, face_eq := fun _ => rfl, old := O,
          sectionAt := fun c => ((a c).sections _).symm ⟨old c, agrees c⟩,
          old_eq := fun c => congrArg (fun s => s.val.val)
            (((a c).sections _).apply_symm_apply ⟨old c, agrees c⟩) }

private theorem topMap_data : topMap j i (dataOfTop j i y hy) = y := by
  apply pushout.hom_ext
  · rw [topMap, pushout.inl_desc]; rfl
  · rw [topMap, pushout.inr_desc]; rfl

/-- Exact global lifting class, not just its sufficiency. In the reverse
direction pull back ANY Reedy diagram along the bottom of its square,
use arbitrary natural prescriptions on the face/old union, and project. -/
theorem allUnmarked_iff_projective :
    AllUnmarked j i ↔ projectiveL (unionMap j i) := by
  refine ⟨?_, allUnmarked_of_projective j i⟩
  intro hs A B f hf
  constructor
  intro t b sq
  let P := pullback f b
  let π : P ⟶ W := pullback.snd f b
  let z : P ⟶ A := pullback.fst f b
  have hπ (c : I) : IsReedyFibration (π.app c) :=
    isReedyFibration_of_isPullback ((IsPullback.of_hasPullback f b).app c) (hf c)
  let liftTop : U j i ⟶ P := pullback.lift t (unionMap j i) sq.w
  have hl : liftTop ≫ π = unionMap j i := pullback.lift_snd _ _ _
  have hr : liftTop ≫ z = t := pullback.lift_fst _ _ _
  let D := dataOfTop j i liftTop hl
  have hh := (relativeHasLift_iff j i D).2 (hs P π hπ D)
  obtain ⟨e⟩ := hh.exists_lift
  have leftFac : unionMap j i ≫ e.l = liftTop :=
    e.fac_left.trans (topMap_data j i liftTop hl)
  have rightFac : e.l ≫ π = 𝟙 W := e.fac_right
  apply CommSq.HasLift.mk'
  refine ⟨e.l ≫ z, ?_, ?_⟩
  · rw [← Category.assoc, leftFac, hr]
  · rw [Category.assoc, show z ≫ f = π ≫ b from pullback.condition, ← Category.assoc,
      rightFac, Category.id_comp]
end RzkBridge.C1MarkedTest.Restrict
