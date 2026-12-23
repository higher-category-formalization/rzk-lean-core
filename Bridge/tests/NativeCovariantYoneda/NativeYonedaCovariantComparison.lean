import NativeYonedaAnyBase
/-! Two concrete models for the pointed representable give equivalent mapping
spaces into every covariant coefficient, even over non-fibrant bases. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.RestrictAny
open Pointed
universe u
noncomputable section
variable {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)
abbrev U := verticalSliceMappingSpace p (covariantRepresentableProjection X a)
abbrev ev := covariantYonedaEvaluation p a
abbrev c := restrictMap p a
theorem square : c a p ≫ ev a p = universal a p := (evaluation_square p a).trans (exact_map a p).symm
theorem categorical (hp : IsReedyLeftFibration p) : SSet.categoricalEquivalences (c a p) := by
  apply SSet.categoricalEquivalences.of_postcomp _ (ev a p) (SSet.categoricalEquivalence_of_rlp_monomorphisms (evaluation_rlp p hp a))
  rw [square]; exact SSet.categoricalEquivalence_of_rlp_monomorphisms (Prefix.evaluation_any a p hp)
theorem spaces (hp : IsReedyLeftFibration p) : IsIso (toKanHomotopyCategory.map (c a p)) :=
  isIso_toKanHomotopyCategory_map_of_categoricalEquivalences (categorical a p hp)
abbrev homOver {S T B : SSet.{u}} (u v : S ⟶ T) (π : T ⟶ B) (f : S ⟶ B) :=
    ∃ H : S ⊗ SSet.coherentIso.{u} ⟶ T,
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = u ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = v ∧ H ≫ π = fst _ _ ≫ f
/-- Strictly over the common evaluation target: an explicit inverse comparison
uses an arbitrarily chosen section of fat evaluation times ordinary evaluation.
Neither triangular homotopy varies the evaluated fiber simplex. -/
theorem inverse (hp : IsReedyLeftFibration p) (t : V a p ⟶ D a p)
    (ht : t ≫ universal a p = 𝟙 _) :
    let i : U a p ⟶ D a p := ev a p ≫ t
    (i ≫ universal a p = ev a p) ∧
    homOver (c a p ≫ i) (𝟙 _) (universal a p) (universal a p) ∧
    homOver (i ≫ c a p) (𝟙 _) (ev a p) (ev a p) := by
  dsimp only
  refine ⟨by rw [Category.assoc,ht,Category.comp_id],?_,?_⟩
  · apply SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms (Prefix.evaluation_any a p hp)
    · rw [Category.assoc,Category.assoc,ht,Category.comp_id,square]
    · exact Category.id_comp _
  · apply SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms (evaluation_rlp p hp a)
    · rw [Category.assoc,Category.assoc,square,ht,Category.comp_id]
    · exact Category.id_comp _
theorem on_family {K : SSet.{u}} (F : direct a p K) :
    ((verticalSliceMappingSpaceHomEquiv p _ K) (toMapping a p K F ≫ c a p)).val =
      compare X a ▷ verticalParameter K ≫ (directSections a p K F).val := by
  rw [restrict_comp]; exact restrictAt_read p a (toMapping a p K F) |>.trans (by simp only [toMapping,Equiv.trans_apply,Equiv.apply_symm_apply])
end
end NativeYoneda.Staged.RestrictAny
#print axioms NativeYoneda.Staged.RestrictAny.categorical
#print axioms NativeYoneda.Staged.RestrictAny.inverse
#print axioms NativeYoneda.Staged.RestrictAny.on_family
