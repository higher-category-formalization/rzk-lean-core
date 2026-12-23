import NativeYonedaOrdinaryNerve
import NativeYonedaStrictSegal
import LeanFormalizations.Quasicategories.FinalObjects
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.OrdinaryBase
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SSet
/-- The vertically discrete walking isomorphism is a genuine boundary test:
the Segal assertion above does not silently imply Rezk completeness. -/
theorem walking_not_complete : ¬ IsRezkComplete (verticallyDiscrete.obj coherentIso.{0}) := by
  intro hp
  let V := coherentIso.{0}
  let X := verticallyDiscrete.obj V
  let A := horizontalWeightedLimit X V
  let B := horizontalWeightedLimit X (Δ[0] : SSet.{0})
  let p : A ⟶ B := horizontalRestriction X coherentIso.sourceInclusion
  let v₀ : A _⦋0⦌ := 𝟙 V
  let v₁ : A _⦋0⦌ := SSet.const coherentIso.x₀
  have e : p.app _ v₀ = p.app _ v₁ := by
    change coherentIso.sourceInclusion ≫ 𝟙 V = coherentIso.sourceInclusion ≫ SSet.const coherentIso.x₀
    rw [Category.comp_id,SSet.comp_const]
    rfl
  let bd := boundaryOneOfVertices v₀ v₁
  have face (i : Fin 2) : boundary.ι i ≫ bd = if i=0 then SSet.yonedaEquiv.symm v₁ else SSet.yonedaEquiv.symm v₀ := by
    simpa only [Equiv.apply_symm_apply,bd] using boundaryOneOfVertices_face (SSet.yonedaEquiv.symm v₀) (SSet.yonedaEquiv.symm v₁) i
  let base : (Δ[1] : SSet.{0}) ⟶ B := SSet.const (p.app _ v₀)
  let sq : CommSq bd (boundary 1).ι p base := ⟨by
    apply boundary.hom_ext; intro i
    rw [← Category.assoc,face,← Category.assoc,boundary.ι_ι]
    change _ = stdSimplex.δ i ≫ SSet.const (p.app _ v₀)
    rw [SSet.comp_const]
    split_ifs <;> rename_i h
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,SSet.yonedaEquiv_const]; exact e.symm
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,SSet.yonedaEquiv_const]⟩
  have liftProp : HasLiftingProperty (boundary 1).ι p := hp _ (modelCategoryQuillen.boundary_ι_mem_I 1)
  obtain ⟨d⟩ := (liftProp.sq_hasLift sq).exists_lift
  have en (i : Fin 2) : stdSimplex.δ i ≫ d.l = if i=0 then SSet.yonedaEquiv.symm v₁ else SSet.yonedaEquiv.symm v₀ := by
    rw [← boundary.ι_ι,Category.assoc,d.fac_left,face]
  have q₀ : stdSimplex.δ (0:Fin 2) ≫ d.l = SSet.yonedaEquiv.symm v₁ := by simpa using en 0
  have q₁ : stdSimplex.δ (1:Fin 2) ≫ d.l = SSet.yonedaEquiv.symm v₀ := by simpa using en 1
  have h (i : Fin 2) :
      SSet.yonedaEquiv (stdSimplex.δ i ≫ d.l) = SSet.yonedaEquiv d.l := by
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ i) ≫ d.l) = _
    rw [← SSet.yonedaEquiv_naturality]
    exact Category.comp_id (SSet.yonedaEquiv d.l : V ⟶ V)
  have bad : v₁ = v₀ := by
    simpa only [q₀,q₁,Equiv.apply_symm_apply] using (h 0).trans (h 1).symm
  have atOne : SSet.coherentIso.x₀ = SSet.coherentIso.x₁ := by
    have hb : (SSet.const coherentIso.x₀ : V ⟶ V) = 𝟙 V := bad
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋0⦌)) coherentIso.x₁
    exact ComposableArrows.ext₀ (congrArg (fun t : ComposableArrows WalkingIso 0 => t.obj 0) w)
  have contradiction : WalkingIso.zero = WalkingIso.one := congrArg nerveEquiv atOne
  cases contradiction
end
end NativeYoneda.OrdinaryBase
#print axioms NativeYoneda.OrdinaryBase.walking_not_complete
