import RzkBridge.C1IndexedMarks

/-!
# Simultaneous lifting with indexed free marks
The solutions below are natural, not tuples of unrelated lifts.
The display class in allMarked_iff is explicitly pointwise Reedy;
the paper's intended nonterminal model assumes injective displays.
No identification between the two classes is asserted.
-/

open CategoryTheory Limits Opposite LeanFormalizations.CompleteSegalSpaces
open RzkBridge.C1Guard
open scoped Simplicial
namespace RzkBridge.C1MarkedTest.Restrict
universe u v w
variable {I : Type w} [Category.{v} I]
variable {K V W E : I ⥤ BisimplicialSet.{u}}

/-- Compatible typed boundary data on the face, and compatible old values.
The old values are actual sections agreeing with that boundary. -/
structure Prescription (j : K ⟶ W) [∀ c, Mono (j.app c)] (i : V ⟶ W) (q : E ⟶ W) where
  face : K ⟶ E
  over : face ≫ q = j
  atFace (c : I) : TypedBoundary (j.app c) (q.app c) := ⟨face.app c, NatTrans.congr_app over c⟩
  face_eq (c : I) : (atFace c).val = face.app c := by rfl
  old : V ⟶ E
  sectionAt (c : I) : SmallReedyDisplay.Over (atFace c).proj (i.app c ≫ 𝟙 _)
  old_eq (c : I) : ((atFace c).underlying (sectionAt c)).val = old.app c

/-- A single natural map giving actual lifts of all the prescribed squares. -/
structure Solution {j : K ⟶ W} [∀ c, Mono (j.app c)] {i : V ⟶ W} {q : E ⟶ W}
    (D : Prescription j i q) where
  value : W ⟶ E
  liftAt (c : I) : (relativeTest (D.atFace c) (D.sectionAt c)).LiftStruct
  val_eq (c : I) : (liftAt c).l = value.app c

theorem Solution.old_fac {j : K ⟶ W} [∀ c, Mono (j.app c)] {i : V ⟶ W} {q : E ⟶ W}
    {D : Prescription j i q} (s : Solution D) (c : I) :
    i.app c ≫ s.value.app c = D.old.app c := by
  rw [← s.val_eq c, ← D.old_eq c]
  simpa only [Category.assoc, relativeInclusion, prescribedMap, pushout.inl_desc_assoc,
    pushout.inl_desc] using congrArg (pushout.inl _ _ ≫ ·) (s.liftAt c).fac_left

/-- The actual identity display has the canonical face j and old section i. -/
noncomputable def identityData (j : K ⟶ W) [∀ c, Mono (j.app c)] (i : V ⟶ W) :
    Prescription j i (𝟙 W) := by
  let a (c : I) : TypedBoundary (j.app c) (𝟙 (W.obj c)) := ⟨j.app c, Category.comp_id _⟩
  let old (c : I) : SmallReedyDisplay.Over (𝟙 (W.obj c)) (i.app c ≫ 𝟙 _) := ⟨i.app c, rfl⟩
  have ag (c : I) : (a c).Agrees (old c) := by
    intro D v e eq
    simpa only [Category.comp_id] using eq
  exact { face := j, over := Category.comp_id _, atFace := a, face_eq := fun _ => rfl,
          old := i, sectionAt := fun c => ((a c).sections _).symm ⟨old c, ag c⟩,
          old_eq := fun c => congrArg (fun q => q.val.val)
            (((a c).sections _).apply_symm_apply ⟨old c, ag c⟩) }

structure MarksOn (E : I ⥤ BisimplicialSet.{u}) where
  system : Subfunctor (components E)
  ids (c : I) : identityComponents (E.obj c) ⊆ system.obj c

def MarksOn.fiber (A : MarksOn E) (c : I) : Marks (E.obj c) := ⟨A.system.obj c, A.ids c⟩
def fullSystem (E : I ⥤ BisimplicialSet.{u}) : MarksOn E := ⟨⊤, fun _ => Set.subset_univ _⟩
variable {X T N L : I ⥤ BisimplicialSet.{u}}
variable {p : X ⟶ T} {f : N ⟶ T} {x : W ⟶ X} {n : W ⟶ N}
variable {h : L ⟶ N} {l : V ⟶ L} {i : V ⟶ W} {j : K ⟶ W} [∀ c, Mono (j.app c)]
variable (a : ∀ c, IsPullback (x.app c) (n.app c) (p.app c) (f.app c))
variable (t : ∀ c, IsPullback (l.app c) (i.app c) (h.app c) (n.app c))
variable (m : Mode) (M : ∀ c, Marks (X.obj c))
variable (hm : ∀ {c d : I} (k : c ⟶ d), (M c).components ⊆ ((M d).pull (X.map k)).components)

def AllUnmarked (j : K ⟶ W) [∀ c, Mono (j.app c)] (i : V ⟶ W) : Prop :=
  ∀ (E : I ⥤ BisimplicialSet.{u}) (q : E ⟶ W), (∀ c, IsReedyFibration (q.app c)) →
    ∀ D : Prescription j i q, Nonempty (Solution D)

def AllMarked (j : K ⟶ W) [∀ c, Mono (j.app c)] : Prop :=
  ∀ (E : I ⥤ BisimplicialSet.{u}) (q : E ⟶ W), (∀ c, IsReedyFibration (q.app c)) →
    ∀ (A : MarksOn E) (D : Prescription j i q),
    (∀ c, Passes m (M c) ((t c).flip.paste_horiz (a c)) (A.fiber c) (D.old.app c)) →
    ∃ s : Solution D, ∀ c, Passes m (M c) (a c) (A.fiber c) (s.value.app c)

include hm in
/-- Exact obstruction for a genuine natural section. It does not replace
coherent unmarked solvability by objectwise solvability. -/
theorem allMarked_iff :
    AllMarked a t m M j ↔ AllUnmarked j i ∧ ∀ c, Covered (a c) (t c) m (M c) := by
  constructor
  · intro H
    constructor
    · intro E q hq D
      obtain ⟨s, _⟩ := H E q hq (fullSystem E) D
        (fun c => passes_full m (M c) ((t c).flip.paste_horiz (a c)) (D.old.app c))
      exact ⟨s⟩
    · let A : MarksOn W := ⟨leastSystem a t m M hm, fun c => (leastMarks (a c) (t c) m (M c)).identities_le⟩
      let D := identityData j i
      have old (c : I) : Passes m (M c) ((t c).flip.paste_horiz (a c)) (A.fiber c) (D.old.app c) :=
        fun v => Or.inr ⟨v, rfl⟩
      obtain ⟨s, ps⟩ := H W (𝟙 W) (fun c => isReedyFibration_of_isIso (𝟙 (W.obj c))) A D old
      intro c
      have e : s.value.app c = 𝟙 (W.obj c) := by
        rw [← s.val_eq c]
        simpa only [NatTrans.id_app, Category.comp_id] using (s.liftAt c).fac_right
      have hs := ps c
      rw [e] at hs
      exact (passes_least_iff (a c) (t c)).1 hs
  · rintro ⟨H, hc⟩ E q hq A D old
    obtain ⟨s⟩ := H E q hq D
    refine ⟨s, fun c => passes_of_covered (a c) (t c) (hc c) ?_⟩
    simpa only [s.old_fac c] using old c
end RzkBridge.C1MarkedTest.Restrict
