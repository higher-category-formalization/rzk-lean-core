import QFY
import QFO
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGA
noncomputable section
universe u
/-- Over any terminal base, absolute and relative weighted restrictions
are the same lifting test up to an *actual codomain isomorphism*. -/
theorem rel_abs {E T : BisimplicialSet.{u}} (hT : IsTerminal T) (p : E ⟶ T) {K L : SSet.{u}} (i : K ⟶ L) :
    (monomorphisms SSet.{u}).rlp (horizontalRestriction E i) →
      (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p i) := by
  let q := pullback.fst (horizontalWeightedLimitMap p K) (horizontalRestriction T i)
  let : IsIso (horizontalRestriction T i) :=
    isIso_of_isTerminal (hT.isTerminalObj (horizontalWeightedLimitFunctor L) T)
      (hT.isTerminalObj (horizontalWeightedLimitFunctor K) T) _
  let : IsIso q := inferInstanceAs (IsIso (pullback.fst _ _))
  let e : Arrow.mk (relativeHorizontalRestriction p i) ≅ Arrow.mk (horizontalRestriction E i) :=
    Arrow.isoMk (Iso.refl _) (asIso q) (by change 𝟙 _ ≫ horizontalRestriction E i = relativeHorizontalRestriction p i ≫ q; rw [Category.id_comp]; exact (relativeHorizontalRestriction_fst p i).symm)
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e).2
/-- The coherent nerve of every Kan simplicial set is a genuine Reedy-left
coefficient over any terminal bisimplicial base. The argument uses the
initial vertex, not only ordinary Reedy fibrancy or the Segal conditions. -/
theorem coherent_left (A : SSet.{u}) [A.KanComplex] {T : BisimplicialSet.{u}} (hT : IsTerminal T) (p : coherentNerve.obj A ⟶ T) :
    IsReedyLeftFibration p := by
  refine ⟨(isReedyFibration_iff_isReedyFibrant_of_isTerminal hT p).2 (coherentNerve_isReedyFibrant_of_quasicategory A),?_⟩
  intro n
  let i := horizontalInitialVertex.{u} n
  apply rel_abs hT p i
  let e : Arrow.mk (horizontalRestriction (coherentNerve.obj A) i) ≅
      Arrow.mk (ordinalGroupoidSingular.map ((pre i).app A)) :=
    Arrow.isoMk (coherentNerveWeightedLimitIso Δ[n] A) (coherentNerveWeightedLimitIso Δ[0] A)
      (coherentNerveWeightedLimitIso_natural_weight i A).symm
  apply ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e).2
  apply ordinalGroupoidSingular_rlp_monomorphisms
  exact SSet.anodyneExtensions.rlp_pre (Q := A) (i := i) (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_initialVertex n))
#print axioms rel_abs
#print axioms coherent_left
end
end QGA
