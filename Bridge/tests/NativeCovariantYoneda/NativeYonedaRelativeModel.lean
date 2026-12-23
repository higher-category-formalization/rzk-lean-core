import NativeYonedaStrictComparison
/-! An ordinary-join family, together with a prescribed staged realization on a
vertical boundary, extends to an actual staged Π family without changing the
given ordinary family or the boundary. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.RestrictAny
open Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)
theorem extend_model (hp : IsReedyLeftFibration p) {K L : SSet.{u}} (r : K ⟶ L) [Mono r]
    (F : direct a p K) (G : L ⟶ U a p) (agree : toMapping a p K F ≫ c a p = r ≫ G) :
    ∃ Φ : direct a p L, reparamK a p r Φ = F ∧ toMapping a p L Φ ≫ c a p = G ∧
      result a p Φ = G ≫ ev a p := by
  let sq : CommSq (toMapping a p K F) r (c a p) G := ⟨agree⟩
  let := rlp p hp a r (inferInstance : Mono r)
  let Φ := (toMapping a p L).symm sq.lift
  have hΦ : toMapping a p L Φ = sq.lift := Equiv.apply_symm_apply _ _
  refine ⟨Φ,(toMapping a p K).injective ?_,?_,?_⟩
  · rw [toMapping_reparam,hΦ,sq.fac_left]
  · rw [hΦ]; exact sq.fac_right
  · rw [evaluated,hΦ,← evaluation_square,← Category.assoc,sq.fac_right]
abbrev paired (X : BisimplicialSet.{u}) (b a : Vertex X) :=
  universal a (covariantRepresentableProjection X b) ≫ (representableFiberIso X b a).hom
theorem paired_rlp (hX : IsSegalSpace X) (b : Vertex X) :
    (monomorphisms SSet.{u}).rlp (paired X b a) :=
  (monomorphisms SSet).rlp.comp_mem _ _
    (Prefix.evaluation_any a _ (isReedyLeftFibration_covariantRepresentableProjection hX b))
    (rlp_of_isIso _ _)
theorem paired_on_family (b : Vertex X) {K : SSet.{u}} (F : direct a (covariantRepresentableProjection X b) K) :
    toMapping a _ K F ≫ paired X b a = result a _ F ≫ (representableFiberIso X b a).hom := by
  rw [evaluated,paired,exact_map,Category.assoc]
end
end NativeYoneda.Staged.RestrictAny
#print axioms NativeYoneda.Staged.RestrictAny.extend_model
#print axioms NativeYoneda.Staged.RestrictAny.paired_rlp
