import QGZ
import QGW
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QHP
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p) (a : Vertex X) (l m : ℕ)
abbrev A := QGZ.A p a
abbrev F := QFN.Fiber p a
abbrev ev := QGZ.denote p a (QGZ.original l m)
include hp
/-- If a transported inverse already comes with a *coherent right triangle*
over the true value fiber, lift that very triangle to a homotopy from the
candidate inverse to a strict section. No equation on the other side or
identification with a chosen inverse is assumed. -/
theorem rectify (s : F p a ⟶ A p a) (H : SSet.Homotopy (s ≫ ev p a l m) (𝟙 _)) :
    ∃ (s' : F p a ⟶ A p a) (J : SSet.Homotopy s s'),
      s' ≫ ev p a l m = 𝟙 _ ∧ J.h ≫ ev p a l m = H.h := by
  have : IsSplitMono (SSet.ι₀ (X := F p a)) := ⟨⟨fst _ _,SSet.ι₀_fst _⟩⟩
  have : HasLiftingProperty (SSet.ι₀ (X := F p a)) (ev p a l m) :=
    (QGZ.full_lambda p a hp) _ (inferInstanceAs (Mono _))
  let sq : CommSq s SSet.ι₀ (ev p a l m) H.h := ⟨H.h₀.symm⟩
  let s' := SSet.ι₁ ≫ sq.lift
  let J : SSet.Homotopy s s' := {h := sq.lift, h₀ := sq.fac_left, h₁ := rfl, rel := by ext d z; exact z.1.2.elim}
  exact ⟨s',J,by dsimp only [s']; rw [Category.assoc,sq.fac_right,H.h₁],sq.fac_right⟩
/-- Any such *specified* inverse induces the inverse of the frozen evaluation
in Ho(Spaces). FunExt for arbitrary C1 families has not been inferred. -/
theorem same_inverse (s : F p a ⟶ A p a) (H : SSet.Homotopy (s ≫ ev p a l m) (𝟙 _)) :
    toKanHomotopyCategory.map s ≫ toKanHomotopyCategory.map (ev p a l m) = 𝟙 _ ∧
    toKanHomotopyCategory.map (ev p a l m) ≫ toKanHomotopyCategory.map s = 𝟙 _ := by
  have hi : IsIso (toKanHomotopyCategory.map (ev p a l m)) := by
    have hh := QGW.spaces p hp a l m
    rw [QFG.map_eq] at hh
    change IsIso (toKanHomotopyCategory.map (QGZ.denote p a (QGZ.original l m)))
    rwa [QGZ.original_map]
  have h := map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ hg => isIso_toKanHomotopyCategory_map_of_anodyneExtensions hg) H
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] at h
  exact ⟨h,by apply (cancel_mono (toKanHomotopyCategory.map (ev p a l m))).mp; simp [h]⟩
#print axioms rectify
#print axioms same_inverse
end
end QHP
