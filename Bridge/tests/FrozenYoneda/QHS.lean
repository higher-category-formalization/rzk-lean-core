import QHR
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHS
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (z : K ⟶ QFH.row X 0) (φ : QFL.Fam p a K) (l m : ℕ)
    (g : QFF.Realize (QFH.env l a z) (QFF.sourceHom l))
abbrev s := QFH.domainEquiv l a z g
abbrev edge := (QFH.sectionEquiv X a K z (s a z l g)).val
abbrev dep := QFL.dependentEdge p a z φ (s a z l g)
abbrev out := ((QFH.beforeEquiv p l m a z) (QFH.interpretedArrow p l m a z φ g)).val
/-- Pair supplied to covariance: the ordered moving arrow and the actual
frozen evaluation at the identity, *not* an endpoint or lift chosen ad hoc. -/
def input : K ⟶ QHR.D p := dep p a z φ l g ≫ QHR.q p
theorem input_edge : input p a z φ l g ≫ pullback.fst _ _ = edge a z l g := by
  rw [input,Category.assoc,QHR.q,initialVertexPullbackMap_fst]
  exact QFL.over _ _ _ _ _
theorem input_source : input p a z φ l g ≫ pullback.snd _ _ =
    QFG.output p a K φ (QFG.bodySpine l m) := by
  rw [input,Category.assoc,QHR.q,initialVertexPullbackMap_snd]
  change dep p a z φ l g ≫ QFM.initial E ⦋1⦌ = _
  rw [QFM.initial_one]; exact (QFL.literal p a z φ l m g).1
/-- The actual source-dependent application at a moving arrow is coherently
equal, *in the varying target fiber*, to the endpoint of the chosen center
of lifts. This is the model comparison underlying twice-pointwise Yoneda,
not a synthetic Π/FunExt or horizontal-coherence theorem. -/
theorem dependent_transport (hp : IsReedyLeftFibration p) (c : QHR.Choice p) :
    ∃ J : K ⊗ SSet.coherentIso.{u} ⟶ QFH.row E 0,
      lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ J =
        input p a z φ l g ≫ QHR.transport p c ∧
      lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ J = out p a z φ l m g ∧
      J ≫ p.app (op ⦋0⦌) = fst K _ ≫ z := by
  let f := dep p a z φ l g
  let b := input p a z φ l g
  obtain ⟨H,h₀,h₁,hb⟩ := QHR.compare p c hp b f rfl
  refine ⟨H ≫ E.δ 0,?_,?_,?_⟩
  · rw [← Category.assoc,h₀,Category.assoc]; rfl
  · rw [← Category.assoc,h₁]
    exact (QFL.literal p a z φ l m g).2.1
  · have n : E.δ (0 : Fin 2) ≫ p.app (op ⦋0⦌) = p.app (op ⦋1⦌) ≫ X.δ 0 := p.naturality _
    have proj := congrArg (· ≫ pullback.fst _ _) hb
    simp only [Category.assoc,QHR.q,initialVertexPullbackMap_fst] at proj
    have ee : b ≫ pullback.fst _ _ = edge a z l g := input_edge p a z φ l g
    have et : edge a z l g ≫ X.δ 0 = z := (QFH.sectionEquiv X a K z (s a z l g)).property.2
    rw [Category.assoc,n,← Category.assoc,proj,ee,Category.assoc,et]
#print axioms input_edge
#print axioms input_source
#print axioms dependent_transport
end
end QHS
