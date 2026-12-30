import RzkBridge.OrdinalIdentity

/-!
# Base change of chosen vertical path displays

The chosen presentation of a vertical identity display and the underlying
vertical cylinder commute with the same cartesian change of base. The
comparison also computes on sections paired into the original display.
-/

open CategoryTheory Limits MonoidalCategory Semantics
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay (Over precompose)

namespace RzkBridge.OrdinalPathBaseChange

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {μ : Cardinal.{u}} {Γ Δ T : BisimplicialSet.{u}}
variable (A : RealizedTable μ μ Γ) (a b : Section (ordinalSplit μ) A)
variable (σ : Δ ⟶ Γ) (hμ : μ.IsInaccessible)

local notation "F" => VerticalPath.form A a b hμ
local notation "Aσ" => RealizedTable.reindex A σ
local notation "re" => Comprehension.reindex (ordinalComprehension μ) σ
local notation "Fσ" => VerticalPath.form Aσ (re a) (re b) hμ

/-- The comparison from the chosen path display after base change. -/
def reindexMap : (Fσ).display.total ⟶ (F).display.total :=
  changeSource (M := ordinalSplit μ) (VerticalPath.form_reindex A a b σ hμ)
    ((F).property.regular.reindexMap σ)

private theorem changeSource_pullback {X Y : RealizedTable μ μ Δ} {E : BisimplicialSet.{u}}
    {f : X.display.total ⟶ E} {p : E ⟶ Γ} (e : X = Y)
    (h : IsPullback f X.display.proj p σ) :
    IsPullback (changeSource (M := ordinalSplit μ) e f) Y.display.proj p σ := by
  cases e
  exact h

/-- The comparison is cartesian over the supplied base map. -/
theorem cartesian : IsPullback (reindexMap A a b σ hμ) (Fσ).display.proj (F).display.proj σ :=
  changeSource_pullback σ (VerticalPath.form_reindex A a b σ hμ) ((F).display_reindex σ)

/-- The two chosen presentations of the same generalized path across the
base-change square. -/
def atTests (τ : T ⟶ Δ) : Over (Fσ).display.proj τ ≃ Over (F).display.proj (τ ≫ σ) :=
  (VerticalPath.present Aσ (re a) (re b) hμ τ).symm.trans
    ((VerticalPath.compareEquiv A a b σ τ).trans (VerticalPath.present A a b hμ (τ ≫ σ)))

/-- The generalized element moves along the actual display comparison. -/
theorem atTests_val (τ : T ⟶ Δ) (s : Over (Fσ).display.proj τ) :
    (atTests A a b σ hμ τ s).val = s.val ≫ reindexMap A a b σ hμ := by
  let e := VerticalPath.present Aσ (re a) (re b) hμ τ
  let w := e.symm s
  let k := reindexMap A a b σ hμ
  let q := VerticalPath.comparison A a b hμ
  let q' := VerticalPath.comparison Aσ (re a) (re b) hμ
  have hq : q' ≫ k = VerticalPath.pullMap A a b σ ≫ q :=
    VerticalPath.comparison_reindex A a b σ hμ
  calc
    (atTests A a b σ hμ τ s).val = (VerticalPath.compareEquiv A a b σ τ w).val ≫ q := rfl
    _ = (w.val ≫ VerticalPath.pullMap A a b σ) ≫ q := by
      rw [VerticalPath.compare_val]
    _ = (e w).val ≫ k := by
      change (w.val ≫ VerticalPath.pullMap A a b σ) ≫ q = (w.val ≫ q') ≫ k
      rw [Category.assoc, ← hq, ← Category.assoc]
    _ = s.val ≫ k := congrArg (fun z => z.val ≫ k) (e.apply_symm_apply s)

/-- The inverse recovers the specified pullback lift over the same test. -/
theorem atTests_symm_val (τ : T ⟶ Δ) (s : Over (F).display.proj (τ ≫ σ)) :
    ((atTests A a b σ hμ τ).symm s).val = (cartesian A a b σ hμ).lift s.val τ s.property := by
  let e := atTests A a b σ hμ τ
  let t := e.symm s
  let h := cartesian A a b σ hμ
  apply h.hom_ext
  · exact ((atTests_val A a b σ hμ τ t).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply s))).trans (h.lift_fst _ _ _).symm
  · exact t.property.trans (h.lift_snd _ _ _).symm

/-- Reading the generalized path commutes with the actual base change of its
cylinder, including the two endpoint conditions. -/
theorem atTests_cylinder (τ : T ⟶ Δ) (s : Over (Fσ).display.proj τ) :
    VerticalPath.pathsOver A a b hμ (τ ≫ σ) (atTests A a b σ hμ τ s) =
      VerticalPath.changeBody A a b σ τ (VerticalPath.pathsOver Aσ (re a) (re b) hμ τ s) := by
  simp only [atTests, VerticalPath.pathsOver, VerticalPath.compareEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem samePathRead {τ ρ : T ⟶ Γ} {s : Over (F).display.proj τ}
    {t : Over (F).display.proj ρ} (h : s.val = t.val) :
    (VerticalPath.pathsOver A a b hμ τ s).val = (VerticalPath.pathsOver A a b hμ ρ t).val := by
  have eq : τ = ρ := s.property.symm.trans ((congrArg (· ≫ (F).display.proj) h).trans t.property)
  subst ρ
  exact congrArg (fun z => (VerticalPath.pathsOver A a b hμ τ z).val) (Subtype.ext h)

private theorem transport_section_comp {X Y : RealizedTable μ μ Δ} (e : X = Y)
    (z : Section (ordinalSplit μ) X) (k : X.display.total ⟶ T) :
    (z.transport e).val ≫ changeSource (M := ordinalSplit μ) e k = z.val ≫ k := by
  cases e
  rfl

private theorem pathsOver_project (w : Section (ordinalSplit μ) Fσ) (q : Over (F).display.proj σ)
    (hw : w.val ≫ reindexMap A a b σ hμ = q.val) :
    (VerticalPath.pathsOver A a b hμ σ q).val =
      (VerticalPath.sections Aσ (re a) (re b) hμ w).val ≫ A.property.regular.reindexMap σ := by
  let t : Over (F).display.proj (𝟙 Δ ≫ σ) := atTests A a b σ hμ (𝟙 Δ) w
  have ht : t.val = q.val := (atTests_val A a b σ hμ (𝟙 Δ) w).trans hw
  have hr : (VerticalPath.pathsOver A a b hμ (𝟙 Δ ≫ σ) t).val =
      (VerticalPath.sections Aσ (re a) (re b) hμ w).val ≫ A.property.regular.reindexMap σ :=
    congrArg (fun p : VerticalPath.Body A a b (𝟙 Δ ≫ σ) => p.val)
      (atTests_cylinder A a b σ hμ (𝟙 Δ) w)
  exact (samePathRead A a b hμ (τ := σ) (ρ := 𝟙 Δ ≫ σ) (s := q) (t := t) ht.symm).trans hr

/-- Pairing a section into the original identity display reads the same
cylinder as its transported section of the identity display over `Δ`. -/
theorem pathsOver_pair (z : Section (ordinalSplit μ) ((F).reindex σ)) :
    let P := ordinalComprehension μ
    let w := z.transport (VerticalPath.form_reindex A a b σ hμ)
    let q := P.pair σ F z
    (VerticalPath.pathsOver A a b hμ σ q).val =
      (VerticalPath.sections Aσ (re a) (re b) hμ w).val ≫ A.property.regular.reindexMap σ :=
  pathsOver_project A a b σ hμ (z.transport (VerticalPath.form_reindex A a b σ hμ))
    ((ordinalComprehension μ).pair σ F z)
    (transport_section_comp (VerticalPath.form_reindex A a b σ hμ) z
      ((F).property.regular.reindexMap σ))

/-- The selected reindexing of an ordinary path section reads pointwise as
precomposition by the base map on the original cylinder. -/
theorem sections_reindex (z : Section (ordinalSplit μ) F) :
    (VerticalPath.sections Aσ (re a) (re b) hμ
      ((re z).transport (VerticalPath.form_reindex A a b σ hμ))).val ≫
        A.property.regular.reindexMap σ =
      (σ ▷ verticalInterval) ≫ (VerticalPath.sections A a b hμ z).val := by
  let P := ordinalComprehension μ
  let q : Over (F).display.proj σ := P.pair σ F (P.reindex σ z)
  let t : Over (F).display.proj (σ ≫ 𝟙 Γ) := precompose (σ := 𝟙 Γ) z σ
  have hq : q.val = σ ≫ z.val := P.pair_reindex σ z
  have hr : (VerticalPath.pathsOver A a b hμ σ q).val =
      (VerticalPath.pathsOver A a b hμ (σ ≫ 𝟙 Γ) t).val :=
    samePathRead A a b hμ (τ := σ) (ρ := σ ≫ 𝟙 Γ) (s := q) (t := t) hq
  calc
    _ = (VerticalPath.pathsOver A a b hμ σ q).val :=
      (pathsOver_pair A a b σ hμ (P.reindex σ z)).symm
    _ = (VerticalPath.pathsOver A a b hμ (σ ≫ 𝟙 Γ) t).val := hr
    _ = _ := VerticalPath.pathsOver_precompose A a b hμ (𝟙 Γ) z σ

end

end RzkBridge.OrdinalPathBaseChange
