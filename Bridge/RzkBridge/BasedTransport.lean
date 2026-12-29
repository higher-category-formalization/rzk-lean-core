import RzkBridge.OrdinalBasedJ
import RzkBridge.VerticalComparison

/-!
# Transport in a chosen dependent Reedy display

The motive of sHoTT's `transport` pulls the original dependent display back
along the endpoint of the based path context. Its method is the original
section under the reflexive cartesian square. The installed based eliminator
and a lift of the same vertical cylinder give terminal values connected over
the specified endpoint, relative to the reflexive tuple.
-/

open CategoryTheory Limits MonoidalCategory Semantics
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay (Over precompose)

namespace RzkBridge.BasedTransport

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
variable {Γ T : BisimplicialSet.{u}} {A : RealizedTable μ μ Γ}
variable (a : Section (ordinalSplit μ) A)

private abbrev P := ordinalComprehension μ
private abbrev D := ordinalIdentityTypes hμ

abbrev context := (D hμ).PathContext a
abbrev endpoint : context hμ a ⟶ A.display.total := ((D hμ).pathBinder a).display.proj
abbrev base : context hμ a ⟶ Γ := BasedPath.base hμ a
abbrev reflexive : Γ ⟶ context hμ a := BasedPath.refl hμ a

private abbrev generic : Over (base hμ a) (base hμ a) := ⟨𝟙 _, Category.id_comp _⟩

/-- The actual universal cylinder classified by the based path context. -/
def cylinder := BasedPath.pathEquiv hμ a (base hμ a) (generic hμ a)

/-- Replacing the universal tuple by a generalized point reads its actual path. -/
theorem cylinder_at (τ : T ⟶ Γ) (z : Over (base hμ a) τ) :
    (z.val ▷ verticalInterval) ≫ (cylinder hμ a).val =
      (BasedPath.pathEquiv hμ a τ z).val := by
  let s := precompose (generic hμ a) z.val
  have h := BasedPath.pathEquiv_precompose hμ a (base hμ a) (generic hμ a) z.val
  have read (σ : T ⟶ Γ) (w : Over (base hμ a) σ) (sameBase : σ = τ) (sameMap : w.val = z.val) :
      (BasedPath.pathEquiv hμ a σ w).val = (BasedPath.pathEquiv hμ a τ z).val := by
    subst σ
    exact congrArg (fun t => (BasedPath.pathEquiv hμ a τ t).val) (Subtype.ext sameMap)
  exact h.symm.trans (read _ s z.property (Category.comp_id _))

theorem cylinder_terminal :
    verticalEndpoint (context hμ a) 1 ≫ (cylinder hμ a).val = endpoint hμ a := by
  let w := VerticalPath.pathsOver (A.reindex A.display.proj)
    ((P).reindex A.display.proj a) ((P).generic A) hμ
    (𝟙 (context hμ a) ≫ endpoint hμ a) ⟨𝟙 _, rfl⟩
  change verticalEndpoint (context hμ a) 1 ≫ w.val ≫ A.property.regular.reindexMap A.display.proj = _
  rw [← Category.assoc, w.property.2.2, Category.assoc]
  change _ ≫ ((P).generic A).val ≫ A.property.regular.reindexMap A.display.proj = _
  have genericOver : ((P).generic A).val ≫ A.property.regular.reindexMap A.display.proj =
      𝟙 A.display.total := (P).pair_generic A
  rw [genericOver, Category.comp_id, Category.id_comp]

theorem cylinder_reflexive :
    (reflexive hμ a ▷ verticalInterval) ≫ (cylinder hμ a).val = fst Γ verticalInterval ≫ a.val :=
  (cylinder_at hμ a (𝟙 Γ) ⟨reflexive hμ a, BasedPath.refl_base hμ a⟩).trans
    (BasedPath.pathEquiv_refl hμ a)

private theorem reflexive_endpoint : reflexive hμ a ≫ endpoint hμ a = a.val :=
  (D hμ).pathTuple_endpoint a a ((D hμ).refl a)

variable (B : RealizedTable μ μ A.display.total)

abbrev motive := B.reindex (endpoint hμ a)

private abbrev chart := B.property.regular.reindexMap (endpoint hμ a)
private abbrev reflexiveChart :=
  (motive hμ a B).property.regular.reindexMap (reflexive hμ a)

private theorem reflexiveSquare :
    IsPullback (reflexiveChart hμ a B ≫ chart hμ a B)
      (((motive hμ a B).reindex (reflexive hμ a)).display.proj) B.display.proj a.val := by
  simpa only [reflexive_endpoint] using
    ((motive hμ a B).display_reindex (reflexive hμ a)).paste_horiz
      (B.display_reindex (endpoint hμ a))

/-- The original section over the initial endpoint, read in the reflexive motive. -/
def method (u : Over B.display.proj a.val) :
    Section (ordinalSplit μ) ((motive hμ a B).reindex (reflexive hμ a)) :=
  let sq := reflexiveSquare hμ a B
  let eq : u.val ≫ B.display.proj = 𝟙 Γ ≫ a.val :=
    u.property.trans (Category.id_comp _).symm
  ⟨sq.lift u.val (𝟙 Γ) eq, sq.lift_snd _ _ _⟩

/-- The installed `ind-path`, with the endpoint-pulled motive and original method. -/
def chosen (u : Over B.display.proj a.val) : Section (ordinalSplit μ) (motive hμ a B) :=
  (ordinalBasedElimination hμ).extend a (motive hμ a B) (method hμ a B u)

/-- Read the installed transport in the original dependent display. -/
def transported (u : Over B.display.proj a.val) : Over B.display.proj (endpoint hμ a) :=
  ⟨(chosen hμ a B u).val ≫ chart hμ a B, by
    have chosenOver : (chosen hμ a B u).val ≫ (motive hμ a B).display.proj =
        𝟙 (context hμ a) := (chosen hμ a B u).property
    rw [Category.assoc, (B.display_reindex (endpoint hμ a)).w, ← Category.assoc,
      chosenOver, Category.id_comp]⟩

/-- Restrict the chosen section along any path tuple, then read it in
the original dependent display. Abstracting the tuple also allows a
generalized test with a different domain. -/
theorem transported_at (u : Over B.display.proj a.val) (z : T ⟶ context hμ a) :
    ((P).reindex z (chosen hμ a B u)).val ≫
        (motive hμ a B).property.regular.reindexMap z ≫ B.property.regular.reindexMap (endpoint hμ a) =
      z ≫ (transported hμ a B u).val := by
  have pairEq : ((P).reindex z (chosen hμ a B u)).val ≫
      (motive hμ a B).property.regular.reindexMap z = z ≫ (chosen hμ a B u).val :=
    (P).pair_reindex z (chosen hμ a B u)
  rw [← Category.assoc, pairEq]
  exact Category.assoc _ _ _

theorem transported_reflexive (u : Over B.display.proj a.val) :
    reflexive hμ a ≫ (transported hμ a B u).val = u.val := by
  let j := chosen hμ a B u
  have beta : (P).reindex (reflexive hμ a) j = method hμ a B u :=
    (ordinalBasedElimination hμ).extend_refl a (motive hμ a B) (method hμ a B u)
  have pairEq : ((P).reindex (reflexive hμ a) j).val ≫ reflexiveChart hμ a B =
      reflexive hμ a ≫ j.val := (P).pair_reindex (reflexive hμ a) j
  change reflexive hμ a ≫ j.val ≫ chart hμ a B = u.val
  rw [← Category.assoc, ← pairEq, beta, Category.assoc]
  exact (reflexiveSquare hμ a B).lift_fst _ _ _

/-- The same base cylinder has a lift from the original term. On the
reflexive tuple this lift is the constant cylinder. -/
theorem exists_cylinder_lift (u : Over B.display.proj a.val) :
    ∃ L : context hμ a ⊗ verticalInterval ⟶ B.display.total,
      verticalEndpoint _ 0 ≫ L = base hμ a ≫ u.val ∧
      (reflexive hμ a ▷ verticalInterval) ≫ L = fst Γ verticalInterval ≫ u.val ∧
      L ≫ B.display.proj = (cylinder hμ a).val := by
  let : Mono (reflexive hμ a) := BasedPath.reflexive_mono hμ a
  apply exists_relativeVerticalHomotopyLift (reflexive hμ a) 0 B.display.reedy
    (base hμ a ≫ u.val) (fst Γ verticalInterval ≫ u.val) (cylinder hμ a).val
  · rw [← Category.assoc, BasedPath.refl_base, Category.id_comp, verticalEndpoint_fst_assoc]
  · rw [Category.assoc, u.property, (cylinder hμ a).property.2]
  · rw [Category.assoc, u.property, cylinder_reflexive]

private theorem compare_sections {M : RealizedTable μ μ (context hμ a)}
    (j g : Section (ordinalSplit μ) M) (agree : reflexive hμ a ≫ j.val = reflexive hμ a ≫ g.val) :
    RelativeVerticalPath (reflexive hμ a) M.display.proj (𝟙 (context hμ a)) j.val g.val := by
  let i := reflexive hμ a
  let C := context hμ a
  let q := VerticalPath.proj M.display.proj j.val g.val
  let read {U : BisimplicialSet.{u}} (τ : U ⟶ C) :=
    VerticalPath.sectionEquiv M.display.proj j.val g.val τ
  have jOver : j.val ≫ M.display.proj = 𝟙 C := j.property
  let b := (read i).symm ⟨fst Γ verticalInterval ≫ i ≫ j.val,
    by rw [Category.assoc, Category.assoc, jOver, Category.comp_id],
    verticalEndpoint_fst_assoc _ _ _,
    (verticalEndpoint_fst_assoc _ _ _).trans agree⟩
  let sq : CommSq b.val i q (𝟙 C) := ⟨b.property.trans (Category.comp_id _).symm⟩
  have hq : IsReedyFibration q := VerticalPath.reedy M.display.reedy j.property g.property
  let : sq.HasLift := (BasedPath.reflexive_lifts hμ a hq).sq_hasLift sq
  let gLift : Over q (𝟙 C) := ⟨sq.lift, sq.fac_right⟩
  let k := read (𝟙 C) gLift
  refine ⟨k.val, k.property.2.1.trans (Category.id_comp _),
    k.property.2.2.trans (Category.id_comp _), k.property.1, ?_⟩
  have h := VerticalPath.sectionEquiv_precompose M.display.proj j.val g.val (𝟙 C) gLift i
  have eq {τ : Γ ⟶ C} (t : Over q τ) (ht : t.val = b.val) : (read τ t).val = (read i b).val := by
    have same : τ = i := t.property.symm.trans ((congrArg (· ≫ q) ht).trans b.property)
    subst τ
    exact congrArg (fun z => (read i z).val) (Subtype.ext ht)
  exact h.symm.trans ((eq (precompose gLift i) sq.fac_left).trans
    (congrArg Subtype.val ((read i).apply_symm_apply _)))

/-- Any supplied lift of the original base cylinder with the reflexive
restriction has a terminal value connected to the installed transport over
the original terminal endpoint. The comparison is constant on reflexivity. -/
theorem compare_terminal (u : Over B.display.proj a.val)
    (L : context hμ a ⊗ verticalInterval ⟶ B.display.total)
    (over : L ≫ B.display.proj = (cylinder hμ a).val)
    (onReflexive : (reflexive hμ a ▷ verticalInterval) ≫ L = fst Γ verticalInterval ≫ u.val) :
    RelativeVerticalPath (reflexive hμ a) B.display.proj (endpoint hμ a)
      (transported hμ a B u).val (verticalEndpoint _ 1 ≫ L) := by
  let p := B.display_reindex (endpoint hμ a)
  let j := chosen hμ a B u
  let finish := verticalEndpoint (context hμ a) 1 ≫ L
  have finishOver : finish ≫ B.display.proj = 𝟙 _ ≫ endpoint hμ a := by
    change (verticalEndpoint _ 1 ≫ L) ≫ B.display.proj = _
    rw [Category.assoc, over, cylinder_terminal, Category.id_comp]
  let g : Section (ordinalSplit μ) (motive hμ a B) :=
    ⟨p.lift finish (𝟙 _) finishOver, p.lift_snd _ _ _⟩
  have gChart : g.val ≫ chart hμ a B = finish := p.lift_fst _ _ _
  have agrees : reflexive hμ a ≫ j.val = reflexive hμ a ≫ g.val := by
    apply p.hom_ext
    · rw [Category.assoc, Category.assoc, gChart]
      change reflexive hμ a ≫ (transported hμ a B u).val =
        reflexive hμ a ≫ verticalEndpoint (context hμ a) 1 ≫ L
      rw [transported_reflexive, ← verticalEndpoint_whiskerRight_assoc, onReflexive,
        verticalEndpoint_fst_assoc]
    · have jOver : j.val ≫ (motive hμ a B).display.proj = 𝟙 (context hμ a) := j.property
      have gOver : g.val ≫ (motive hμ a B).display.proj = 𝟙 (context hμ a) := g.property
      rw [Category.assoc, Category.assoc, jOver, gOver]
  obtain ⟨k, left, right, kOver, kRefl⟩ := compare_sections hμ a j g agrees
  refine ⟨k ≫ chart hμ a B, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, left]
    rfl
  · rw [← Category.assoc, right, gChart]
  · rw [Category.assoc, p.w, ← Category.assoc, kOver, Category.comp_id]
  · rw [← Category.assoc, kRefl, Category.assoc, Category.assoc]
    rfl

end

end RzkBridge.BasedTransport
