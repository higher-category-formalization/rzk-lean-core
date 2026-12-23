import QFI
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
/-! Covariance is not a cure for missing horizontal coherence. -/
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFJ
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem discrete_initial (A : Type u) (n : ℕ) :
    IsIso (horizontalRestriction (constantDiscrete A) (horizontalInitialVertex n)) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (isIso_iff_bijective _).2
  let B := (SimplicialObject.const (Type u)).obj A
  change Function.Bijective (fun f : Δ[n] ⟶ B => horizontalInitialVertex n ≫ f)
  constructor
  · intro f g h
    change horizontalInitialVertex n ≫ f = horizontalInitialVertex n ≫ g at h
    have h' : SSet.const (Y := B) (SSet.yonedaEquiv f : A) = SSet.const (X := (Δ[0] : SSet.{u})) (Y := B) (SSet.yonedaEquiv g : A) := by
      rwa [SSet.stdSimplex.hom_to_const_eq f, SSet.stdSimplex.hom_to_const_eq g,
        SSet.comp_const,SSet.comp_const] at h
    have e := ConcreteCategory.congr_hom (congr_app h' (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)
    exact SSet.yonedaEquiv.injective e
  · intro f
    refine ⟨SSet.const (Y := B) (SSet.yonedaEquiv f),?_⟩
    change horizontalInitialVertex n ≫ SSet.const (Y := B) _ = f
    rw [SSet.comp_const]
    exact (SSet.stdSimplex.hom_to_const_eq f).symm

theorem discrete_terminal (A : Type u) :
    IsReedyLeftFibration (terminal.from (constantDiscrete A)) := by
  refine ⟨(isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal _).2
    (isCompleteSegalSpaceSpec_constantDiscrete A).1.1,?_⟩
  intro n
  let f := terminal.from (constantDiscrete A)
  let i := horizontalInitialVertex.{u} n
  let : IsIso (horizontalRestriction (⊤_ BisimplicialSet.{u}) i) :=
    isIso_of_isTerminal ((terminalIsTerminal (C := BisimplicialSet.{u})).isTerminalObj (horizontalWeightedLimitFunctor Δ[n]) _) ((terminalIsTerminal (C := BisimplicialSet.{u})).isTerminalObj (horizontalWeightedLimitFunctor Δ[0]) _) _
  let q := pullback.fst (horizontalWeightedLimitMap f _) (horizontalRestriction _ i)
  let : IsIso q := inferInstance
  let : IsIso (horizontalRestriction (constantDiscrete A) i) := discrete_initial A n
  have h : relativeHorizontalRestriction f i = horizontalRestriction (constantDiscrete A) i ≫ inv q := by
    rw [← relativeHorizontalRestriction_fst f i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  change (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction f i)
  rw [h]
  exact rlp_of_isIso _ _

theorem baseChange {P E Z X : BisimplicialSet.{u}}
    {a : P ⟶ E} {p : P ⟶ Z} {f : E ⟶ X} {g : Z ⟶ X}
    (h : IsPullback a p f g) (hf : IsReedyLeftFibration f) : IsReedyLeftFibration p :=
  ⟨isReedyFibration_of_isPullback h hf.1,fun n => (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_relativeHorizontalRestriction_of_isPullback h (horizontalInitialVertex n)) (hf.2 n)⟩

theorem product_projection (X : BisimplicialSet.{u}) (A : Type u) :
    IsReedyLeftFibration (CartesianMonoidalCategory.fst X (constantDiscrete A)) := by
  let h := IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct X (constantDiscrete A)) terminalIsTerminal
  exact baseChange h.flip (discrete_terminal A)

theorem example_covariant : IsReedyLeftFibration QFI.Control.p :=
  product_projection QFI.Control.X _

theorem obstruction : IsReedyLeftFibration QFI.Control.p ∧
    ¬ ∃ C : QFI.Coherent QFI.Control.p QFI.Control.π QFI.Control.T,
      C.rows (op ⦋0⦌) = (QFI.rowOf QFI.Control.badAction).val :=
  ⟨example_covariant,QFI.Control.noCoherent⟩
#print axioms discrete_initial
#print axioms discrete_terminal
#print axioms baseChange
#print axioms product_projection
#print axioms example_covariant
#print axioms obstruction
end
end QFJ
