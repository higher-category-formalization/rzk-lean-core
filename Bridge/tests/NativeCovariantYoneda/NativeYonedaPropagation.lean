import NativeYonedaAnyBase
/-! Sharpness control: a Reedy-left coefficient can transport an already specified
point across an edge, even over a bare (not necessarily Segal) base. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.NoComposite
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E : BisimplicialSet.{u}} {K : SSet.{u}} (p : E ⟶ X)
abbrev std (X : BisimplicialSet.{u}) (i : ℕ) := horizontalWeightedLimitStdSimplex X i
theorem post (n : ℕ) : (std E n).inv ≫ horizontalWeightedLimitMap p Δ[n] =
    p.app (op ⦋n⦌) ≫ (std X n).inv := by
  apply (cancel_mono (std X n).hom).1; simp [std,horizontalWeightedLimitStdSimplex_natural]
theorem face (X : BisimplicialSet.{u}) (i : Fin 2) :
    (std X 1).inv ≫ horizontalRestriction X (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫ (std X 0).inv := by
  apply (cancel_mono (std X 0).hom).1
  have h := (horizontalRestrictionStdSimplexArrowIso X (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom.w
  change (std X 1).hom ≫ X.map _ = horizontalRestriction X (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) ≫ (std X 0).hom at h
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← h,Iso.inv_hom_id_assoc]
theorem propagate (hp : IsReedyLeftFibration p)
    (x : K ⟶ E.obj (op ⦋0⦌)) (g : K ⟶ X.obj (op ⦋1⦌))
    (h : x ≫ p.app (op ⦋0⦌) = g ≫ X.δ 1) :
    ∃ y : K ⟶ E.obj (op ⦋0⦌), y ≫ p.app (op ⦋0⦌) = g ≫ X.δ 0 := by
  let i := horizontalInitialVertex.{u} 1
  have agree : (x ≫ (std E 0).inv) ≫ horizontalWeightedLimitMap p Δ[0] =
      (g ≫ (std X 1).inv) ≫ horizontalRestriction X i := by
    rw [Category.assoc,post,Category.assoc,face X 0,← Category.assoc,h,Category.assoc]
    have hh : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
    rw [hh]; rfl
  let b := pullback.lift (x ≫ (std E 0).inv) (g ≫ (std X 1).inv) agree
  obtain ⟨s,_,hs,_,_,_⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms (hp.2 1)
  let W := b ≫ s
  have whole : W ≫ horizontalWeightedLimitMap p Δ[1] = g ≫ (std X 1).inv := by
    rw [← relativeHorizontalRestriction_snd p i]
    change (b ≫ s) ≫ _ ≫ _ = _
    rw [Category.assoc b,← Category.assoc s,hs,Category.id_comp]; exact pullback.lift_snd _ _ _
  let u := W ≫ (std E 1).hom
  have hu : u ≫ p.app (op ⦋1⦌) = g := by
    change (W ≫ (std E 1).hom) ≫ _ = _
    rw [Category.assoc,← horizontalWeightedLimitStdSimplex_natural,← Category.assoc,whole,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  refine ⟨u ≫ E.δ 0,?_⟩
  have h₀ : E.δ 0 ≫ p.app (op ⦋0⦌) = p.app (op ⦋1⦌) ≫ X.δ 0 := p.naturality (SimplexCategory.δ 0).op
  rw [Category.assoc,h₀,← Category.assoc,hu]
end
end NativeYoneda.Staged.NoComposite
#print axioms NativeYoneda.Staged.NoComposite.propagate
