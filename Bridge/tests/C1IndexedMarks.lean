import RzkBridge.C1IndexedMarks
import RzkBridge.ReedyClassifiers
import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction

/-!
Regression for the free componentwise marks in Phase III, split-guards §4.
The parameter is a vertically discrete horizontal interval over a point.
-/

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open RzkBridge.C1MarkedTest
open scoped Simplicial

namespace RestrictRegression
noncomputable section

private abbrev T := pointContext.{0}
private abbrev interval := (Δ[1] : SSet.{0})
private abbrev N := verticallyDiscrete.obj interval
private abbrev zero := op ⦋0⦌
private abbrev one := op ⦋1⦌
private abbrev edge : (N.obj one).obj zero := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private abbrev f : N ⟶ T := pointContextIsTerminal.from N
private theorem target : IsPullback f (𝟙 N) (𝟙 T) f := IsPullback.of_id_snd

-- A vertical path in this column leaves its horizontal simplex unchanged.
private def readComponent : SSet.π₀ (N.obj one) → interval.obj one :=
  SSet.π₀.lift id (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)

private theorem edge_not_identity (v : (N.obj zero).obj zero) :
    ((N.map (SimplexCategory.σ (0 : Fin 1)).op).app zero) v ≠ edge := by
  intro h
  change interval.obj zero at v
  have h₀ := congrArg (fun a : interval.obj one => a (0 : Fin 2)) h
  have h₁ := congrArg (fun a : interval.obj one => a (1 : Fin 2)) h
  change v (0 : Fin 1) = (0 : Fin 2) at h₀
  change v (0 : Fin 1) = (1 : Fin 2) at h₁
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)

private theorem unmarkedEdge : SSet.π₀.mk (X := N.obj one) edge ∉
    Set.range (SSet.mapπ₀ (N.map (SimplexCategory.σ (0 : Fin 1)).op)) := by
  rintro ⟨c, hc⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  exact edge_not_identity v (congrArg readComponent hc)

private abbrev mx := Marks.identities T
private theorem topTest : IsPullback (𝟙 N) (𝟙 N) (𝟙 N) (𝟙 N) := IsPullback.of_id_fst
private theorem botSquare : IsPullback (𝟙 T) (𝟙 T) (𝟙 T) (𝟙 T) := IsPullback.of_id_fst

theorem forward (m : Mode) : (leastMarks target topTest m mx).components ⊆
    ((leastMarks botSquare botSquare m mx).pull f).components := by
  apply Restrict.leastImage target topTest botSquare botSquare
    (sX := 𝟙 T) (sT := 𝟙 T) (sW := f) (sN := f) (sL := f)
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro c hc
    simpa [Marks.pull, edgeMap] using hc

private abbrev ec : SSet.π₀ (N.obj one) := SSet.π₀.mk edge

theorem noFixed : ec ∉ (leastMarks target topTest .fixed mx).components := by
  intro h
  apply unmarkedEdge
  rcases h with h | ⟨v, hv⟩
  · exact h
  · have he : v.edge (topTest.flip.paste_horiz target) = (degeneracy N).app zero v.parameter :=
      v.edge_snd (topTest.flip.paste_horiz target)
    change ec ∈ identityComponents N
    rw [← hv]
    simp only [edgeMap, NatTrans.id_app, SSet.mapπ₀_id_apply, he]
    exact ⟨SSet.π₀.mk v.parameter, SSet.mapπ₀_mk _ _⟩

theorem downstairs (m : Mode) : ec ∈ ((leastMarks botSquare botSquare m mx).pull f).components :=
  Or.inl ⟨SSet.π₀.mk (X := T.obj zero) PUnit.unit, rfl⟩

theorem noReverse : ¬ ((leastMarks botSquare botSquare .fixed mx).pull f).components ⊆
    (leastMarks target topTest .fixed mx).components := fun h => noFixed (h (downstairs .fixed))

theorem movingPositive : ec ∈ (leastMarks target topTest .moving mx).components := by
  let v : TestDomain .moving (𝟙 T) (𝟙 N ≫ f) mx :=
    ⟨edge, PUnit.unit, ⟨SSet.π₀.mk (X := T.obj zero) PUnit.unit, rfl⟩, rfl⟩
  refine Or.inr ⟨v, ?_⟩
  have he : v.edge (topTest.flip.paste_horiz target) = edge := v.edge_snd (topTest.flip.paste_horiz target)
  simpa only [edgeMap, NatTrans.id_app, SSet.mapπ₀_id_apply] using
    congrArg (fun d : (N.obj one).obj zero => SSet.π₀.mk d) he
#print axioms forward
#print axioms noReverse
#print axioms movingPositive
end
end RestrictRegression
