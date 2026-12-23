import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import LeanFormalizations.CompleteSegalSpaces.Segal
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
open CategoryTheory Limits Functor Opposite HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace NativeYoneda.OrdinaryBase
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- In a strict Segal simplicial set, every inner horn has *unique* filler. -/
theorem strict_horn (V : SSet.{u}) [SSet.IsStrictSegal V] (n : ℕ) (i : Fin (n+3))
    (h₀ : 0 < i) (hₙ : i < Fin.last (n+2)) :
    Function.Bijective (fun f : (Δ[n+2] : SSet.{u}) ⟶ V => Λ[n+2,i].ι ≫ f) := by
  constructor
  · intro f g e
    apply SSet.yonedaEquiv.injective
    apply (SSet.StrictSegal.ofIsStrictSegal V).spineInjective
    ext k
    have t := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌))
      ((SSet.horn.spineId.{u} i h₀ hₙ).arrow k)
    change V.map (SimplexCategory.mkOfSucc k).op (f.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 _))) =
      V.map (SimplexCategory.mkOfSucc k).op (g.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
    rw [← f.naturality_apply, ← g.naturality_apply]
    exact t
  · intro b
    obtain ⟨f,hf⟩ := SSet.Quasicategory.hornFilling h₀ hₙ b
    exact ⟨f,hf.symm⟩

private def weights (V K : SSet.{u}) : horizontalWeightedLimit (verticallyDiscrete.obj V) K ≅
    (SimplicialObject.const (Type u)).obj (K ⟶ V) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {d e} θ => by
    apply ConcreteCategory.hom_ext; intro f
    change f ≫ whiskerLeft (verticallyDiscrete.obj V) ((evaluation SimplexCategoryᵒᵖ (Type u)).map θ) = f
    have h : whiskerLeft (verticallyDiscrete.obj V) ((evaluation SimplexCategoryᵒᵖ (Type u)).map θ) = 𝟙 _ := by
      ext x a; rfl
    rw [h]; exact Category.comp_id f)
/-- The vertically discrete nerve is Segal without requiring invertible
arrows of the ordinary category to be identities. -/
theorem segal (V : SSet.{u}) [SSet.IsStrictSegal V] : IsSegalSpace (verticallyDiscrete.obj V) := by
  let X := verticallyDiscrete.obj V
  refine ⟨?_,?_⟩
  · intro n
    let e := weights V (∂Δ[n] : SSet.{u})
    apply (SSet.modelCategoryQuillen.fibration_iff _).2
    apply ((SSet.modelCategoryQuillen.J.rlp).cancel_right_of_respectsIso (matchingMap X n) e.hom).mp
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 (SSet.fibration_of_const _)
  · intro n i h₀ hₙ
    let r := horizontalRestriction X Λ[n+2,i].ι
    let h (d : SimplexCategoryᵒᵖ) : IsIso (r.app d) := (isIso_iff_bijective _).2 (strict_horn V n i h₀ hₙ)
    let : IsIso r := NatIso.isIso_of_isIso_app r
    intro A B j hj
    exact inferInstanceAs (HasLiftingProperty j r)
end
end NativeYoneda.OrdinaryBase
#print axioms NativeYoneda.OrdinaryBase.segal
