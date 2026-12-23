import NativeYonedaNerveStationary
import NativeYonedaVerticalRows
/-! Comparison with the ordinary slice for arbitrary strict categories. -/
open CategoryTheory Limits Opposite MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- Unlike categorical equivalence, this equality survives all strict
parallel arrows and isotropy: the vertex paths of the deformation are identities. -/
theorem collapse_nerve {C : Type u} [SmallCategory C] {n : ℕ}
    (w : pointFatJoin (Δ[n] : SSet.{u}) ⟶ nerve C) :
    pointFatJoinComparison (Δ[n] : SSet.{u}) ≫ pointFatJoinStdSection n ≫ w = w := by
  have h := NerveRigidity.stationary (pointFatJoinStdDeformation n ≫ w) (by
    intro a
    refine ⟨nerveEquiv (w.app _ a), ?_⟩
    rw [Equiv.symm_apply_apply, ← Category.assoc, pointFatJoinStdDeformation_onVertex,
      Category.assoc,SSet.const_comp,SSet.comp_const])
  rw [← Category.assoc,← Category.assoc,ι₀_pointFatJoinStdDeformation,
    ι₁_pointFatJoinStdDeformation, Category.id_comp, Category.assoc] at h
  exact h

/-- Every simplex of the actual fixed-source arrow object in an ordinary
nerve extends uniquely from the ordinary slice, compatibly with all operators. -/
theorem cmp_iso_of_nerve {C : Type u} [SmallCategory C] (P : Under pt.{u})
    (j : P.right ≅ nerve C) : IsIso (cmp.app P) := by
  let loc (d : SimplexCategoryᵒᵖ) : IsIso ((cmp.app P).app d) := by
    obtain ⟨⟨n⟩⟩ := d
    apply (isIso_iff_bijective _).2
    refine ⟨(mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (mono_cmp P) _),?_⟩
    intro y
    let f := decode fat (P:=P) (n:=n) y
    let g := secUnder n ≫ f
    refine ⟨encode ord g, ?_⟩
    apply decode_inj fat (P:=P) (n:=n)
    change (fat.homEquiv _ P).symm (SSet.yonedaEquiv.symm ((cmp.app P).app _ (encode ord g))) = f
    rw [← SSet.yonedaEquiv_symm_comp, underlying]
    change η.app Δ[n] ≫ decode ord (encode ord g) = f
    rw [decode_encode]
    apply Under.UnderMorphism.ext
    apply (cancel_mono j.hom).1
    change ((pointFatJoinComparison _ ≫ pointFatJoinStdSection n ≫ f.right) ≫ j.hom) = _
    rw [Category.assoc,Category.assoc]
    exact collapse_nerve (f.right ≫ j.hom)
  exact NatIso.isIso_of_isIso_app _

/-- Strict over-base isomorphism for every category (not just posets and
not requiring completeness of its vertically discrete nerve). -/
theorem ordinary_nerve_iso (C : Type u) [SmallCategory C]
    (a : Vertex (verticallyDiscrete.obj (nerve C))) :
    IsIso (compare (verticallyDiscrete.obj (nerve C)) a) := by
  let X := verticallyDiscrete.obj (nerve C)
  let loc (n : SimplexCategoryᵒᵖ) : IsIso ((compare X a).app n) := by
    let loc' (d : SimplexCategoryᵒᵖ) : IsIso (((compare X a).app n).app d) := by
      let P := (pointedColumns X a).obj d
      let : IsIso (cmp.app P) := cmp_iso_of_nerve P (Iso.refl (nerve C))
      exact inferInstanceAs (IsIso ((cmp.app P).app n))
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _
end
end NativeYoneda.Pointed
#print axioms NativeYoneda.Pointed.collapse_nerve
#print axioms NativeYoneda.Pointed.ordinary_nerve_iso
