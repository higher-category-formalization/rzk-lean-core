import QGW
import LeanFormalizations.CompleteSegalSpaces.InitialVertexPullback
open CategoryTheory Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGY
universe u
/-- Optional two-tree compatibility test: the verbatim, independently reviewed
Shared #812 module is supplied under its actual module path against the OLD
Shared pin. No package pin, source definition, or integration is changed.
The hypotheses are the real maps of ICERM in every row at vertex zero. -/
theorem explicit_evaluation {E X : BisimplicialSet.{u}} (p : E ⟶ X)
    (hp : IsReedyFibration p) (h : ∀ n, (monomorphisms SSet.{u}).rlp (initialVertexPullbackMap p n))
    (a : Vertex X) : (monomorphisms SSet.{u}).rlp (covariantYonedaEvaluation p a) :=
  QGV.evaluation p ((isReedyLeftFibration_iff_initialVertexPullback p).2 ⟨hp,h⟩) a
theorem explicit_frozen {E X : BisimplicialSet.{u}} (p : E ⟶ X)
    (hp : IsReedyFibration p) (h : ∀ n, (monomorphisms SSet.{u}).rlp (initialVertexPullbackMap p n))
    (a : Vertex X) (l m : Nat) :
    IsIso (toKanHomotopyCategory.map (QFG.realize p a _ (𝟙 _) (QFG.bodySpine l m))) :=
  QGW.spaces p ((isReedyLeftFibration_iff_initialVertexPullback p).2 ⟨hp,h⟩) a l m
#print axioms initialVertexPullbackArrowIso
#print axioms rlp_horizontalInitialVertex_iff
#print axioms explicit_evaluation
#print axioms explicit_frozen
end QGY
