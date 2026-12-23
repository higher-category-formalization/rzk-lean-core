import NativeYonedaTransportCylinder
/-! Comparison to any other actual lift of the same family of horizontal
arrows from the same specified starting points. The homotopy fixes the
base and the start, not just their homotopy classes. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E : BisimplicialSet.{u}} {K : SSet.{u}} (a : Vertex X) (p : E ⟶ X)


/-- Horizontal transpose, as actual maps from Δ[1] in every vertical degree. -/
def weighted {Z : BisimplicialSet.{u}} (g : J ⊗ verticalParameter K ⟶ Z) :
    K ⟶ horizontalWeightedLimit Z Δ[1] where
  app d := ↾fun v => {
    app n := ↾fun i => (g.app n).app d (i,v)
    naturality := by
      intro m n f; apply ConcreteCategory.hom_ext; intro i
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality f) d) (show ((J ⊗ verticalParameter K).obj m).obj d from (i,v)) }
  naturality := by
    intro d c f; apply ConcreteCategory.hom_ext; intro v; apply NatTrans.ext; funext n
    apply ConcreteCategory.hom_ext; intro i
    exact ConcreteCategory.congr_hom ((g.app n).naturality f) (show ((J ⊗ verticalParameter K).obj n).obj d from (i,v))

theorem weighted_post {Z W : BisimplicialSet.{u}} (g : J ⊗ verticalParameter K ⟶ Z) (w : Z ⟶ W) :
    weighted (g ≫ w) = weighted g ≫ horizontalWeightedLimitMap w Δ[1] := rfl

def constantWeight {Z : BisimplicialSet.{u}} (z : verticalParameter K ⟶ Z) : K ⟶ horizontalWeightedLimit Z Δ[0] where
  app d := ↾fun v => {
    app n := ↾fun _ => (z.app n).app d v
    naturality := by
      intro n m f; apply ConcreteCategory.hom_ext; intro _
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (z.naturality f) d) v }
  naturality := by
    intro d c f; apply ConcreteCategory.hom_ext; intro v; apply NatTrans.ext; funext n
    apply ConcreteCategory.hom_ext; intro _
    exact ConcreteCategory.congr_hom ((z.app n).naturality f) v

theorem weighted_at (b : Fin 2) {Z : BisimplicialSet.{u}} (g : J ⊗ verticalParameter K ⟶ Z) :
    weighted g ≫ horizontalRestriction Z (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b)) =
      constantWeight (entry (verticalParameter K) b ≫ g) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro v
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro i
  apply congrArg (fun u => (g.app n).app d (u,v))
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
  rfl

abbrev pr := relativeHorizontalRestriction p (horizontalInitialVertex 1)

variable (F : direct a p K) (g : RawCyl a (verticalParameter K))
abbrev ourLift := horizontalLift a p F (𝟙 _) g

theorem same_data (y : K ⟶ V a p) (hy : result a p F = y) (other : J ⊗ verticalParameter K ⟶ E)
    (hov : other ≫ p = g.val) (hzero : entry (verticalParameter K) 0 ≫ other = rowPoint a p y) :
    weighted (ourLift a p F g) ≫ pr p = weighted other ≫ pr p := by
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,relativeHorizontalRestriction_fst]
    change weighted _ ≫ horizontalRestriction E (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) = _
    rw [weighted_at,weighted_at,ourLift,lift_start a p F _ g y hy,Category.id_comp,hzero]
  · rw [Category.assoc,Category.assoc,relativeHorizontalRestriction_snd,← weighted_post,← weighted_post,hov,ourLift,lift_over]

/-- Every independently chosen lift computes the same covariant transport
up to a coherent homotopy, constant over the specified base and starting
value; the whole lift-choice space is trivial Kan. -/
theorem compare_any (hp : IsReedyLeftFibration p) (y : K ⟶ V a p) (hy : result a p F = y)
    (other : J ⊗ verticalParameter K ⟶ E)
    (hov : other ≫ p = g.val) (hzero : entry (verticalParameter K) 0 ≫ other = rowPoint a p y) :
    let l := weighted (ourLift a p F g)
    let b := l ≫ pr p
    (monomorphisms SSet.{u}).rlp (terminal.from (sectionSpace (pr p) b)) ∧
    ∃ H : K ⊗ SSet.coherentIso.{u} ⟶ horizontalWeightedLimit E Δ[1],
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = l ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = weighted other ∧
      H ≫ pr p = fst _ _ ≫ b := by
  dsimp only
  refine ⟨NativeYoneda.strictLiftSpace_rlp _ (hp.2 1) _,?_⟩
  exact SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms (hp.2 1) rfl (same_data a p F g y hy other hov hzero).symm
end
end NativeYoneda.Staged
#print axioms NativeYoneda.Staged.weighted_at
#print axioms NativeYoneda.Staged.same_data
#print axioms NativeYoneda.Staged.compare_any
