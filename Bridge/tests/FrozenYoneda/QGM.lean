import QGL
open CategoryTheory Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGM
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
theorem pointed_mono {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    {m n : Nat} (α : (Δ[m] : SSet.{u}) ⟶ Δ[n]) [Mono α]
    (h : horizontalInitialVertex m ≫ α = horizontalInitialVertex n) :
    (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p α) := by
  apply QGL.cancel p (horizontalInitialVertex m) α hp.1 (hp.2 m)
  rw [h]; exact hp.2 n
theorem standard_map {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    {m n : Nat} (θ : ⦋m⦌ ⟶ ⦋n⦌) [Mono (SSet.stdSimplex.{u}.map θ)]
    (h : θ.toOrderHom 0 = 0) :
    (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p (SSet.stdSimplex.map θ)) := by
  apply pointed_mono p hp
  unfold horizontalInitialVertex; rw [← Functor.map_comp]
  congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; exact h
theorem positive_face {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyLeftFibration p)
    {n : Nat} (j : Fin (n+1)) :
    (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p (SSet.stdSimplex.δ j.succ)) := by
  let : Mono (SSet.stdSimplex.{u}.map (SimplexCategory.δ j.succ)) := inferInstanceAs (Mono (SSet.stdSimplex.{u}.δ j.succ))
  apply standard_map p hp (SimplexCategory.δ j.succ)
  change j.succ.succAbove 0 = 0; simp
#print axioms pointed_mono
#print axioms standard_map
#print axioms positive_face
end
end QGM
