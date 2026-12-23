import QFV
open CategoryTheory Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFX
noncomputable section
universe u
/-- Relative extension for the actual frozen, source-indexed two-application
spine. The boundary premise and output are equalities of full tested strict
fiber maps; no equality of the first projections is substituted for these. -/
theorem source_fill {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)
    (h : (monomorphisms SSet.{u}).rlp (QFQ.ev p a)) (l m : ℕ)
    {K L : SSet.{u}} (r : K ⟶ L) [Mono r] (φ : QFL.Fam p a K) (y : L ⟶ QFN.Fiber p a)
    (boundary : QFG.realize p a K φ (QFG.bodySpine l m) = r ≫ y) :
    ∃ ψ : QFL.Fam p a L, r ≫ ψ = φ ∧ QFG.realize p a L ψ (QFG.bodySpine l m) = y := by
  have := h r (show Mono r from inferInstance)
  have sq : CommSq φ r (QFQ.ev p a) y := ⟨(QFG.comparison p a K φ _).symm.trans boundary⟩
  exact ⟨sq.lift,sq.fac_left,(QFG.comparison p a L sq.lift _).trans sq.fac_right⟩
/-- Typed as the entire simplicial map: read the original source at the
universal family, then prove categorical equivalence for arbitrary left
coefficients over a rooted simplex. -/
theorem rooted_source {n : ℕ} {E : BisimplicialSet.{0}} (p : E ⟶ QFT.X n) (hp : IsReedyLeftFibration p) (l m : ℕ) :
    SSet.categoricalEquivalences (QFG.realize p (QFT.root n) _ (𝟙 _) (QFG.bodySpine l m)) := by
  rw [QFG.map_eq]
  exact QFV.simplex_equivalence p hp
theorem trivial_source {E X : BisimplicialSet.{u}} (p : E ⟶ X) (hp : IsReedyTrivialFibration p)
    (a : Vertex X) (l m : ℕ) :
    SSet.categoricalEquivalences (QFG.realize p a _ (𝟙 _) (QFG.bodySpine l m)) := by
  rw [QFG.map_eq]
  exact QFV.trivial_equivalence p hp a
/-- A coherent family for a prescribed source value on the entire fiber,
not just a surjectivity assertion for its zero-simplices. -/
theorem normalized_section {n : ℕ} {E : BisimplicialSet.{0}} (p : E ⟶ QFT.X n) (hp : IsReedyLeftFibration p) (l m : ℕ) :
    ∃ s : QFL.Fam p (QFT.root n) (QFN.Fiber p (QFT.root n)),
      QFG.realize p (QFT.root n) _ s (QFG.bodySpine l m) = 𝟙 _ := by
  obtain ⟨s,_,hs,_,_,_⟩ := QFV.simplex_section p hp
  exact ⟨s,(QFG.comparison p _ _ s _).trans hs⟩
#print axioms source_fill
#print axioms rooted_source
#print axioms trivial_source
#print axioms normalized_section
end
end QFX
