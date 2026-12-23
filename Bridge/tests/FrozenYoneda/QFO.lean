import QFN
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction
import LeanFormalizations.Quasicategories.Isofibrations
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFO
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u
abbrev J : SSet.{0} := SSet.coherentIso
abbrev X := coherentNerve.obj (⊤_ SSet.{0})
abbrev E := coherentNerve.obj J
abbrev p : E ⟶ X := coherentNerve.map (terminal.from J)
theorem trivial : IsReedyTrivialFibration p :=
  coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms SSet.coherentIso.rlp_terminal_from
theorem covariant : IsReedyLeftFibration p := by
  have hmono (n : Nat) : Mono (horizontalInitialVertex.{0} n) := ⟨fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨?_,fun n => (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono p).1 trivial (horizontalInitialVertex n)⟩
  intro n
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B i hi
  have hm : Mono i := by
    simp only [SSet.modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hi
    obtain ⟨k,⟨j⟩⟩ := hi
    infer_instance
  exact trivial n i hm

/-! On the vertical zero row the coherent nerve recovers the walking
isomorphism itself. Choose the identity at 0 and the forward arrow 0→1.
They have the same base and initial vertex, but distinct terminal vertices. -/
abbrev e₀ : J _⦋1⦌ := J.σ 0 SSet.coherentIso.x₀
abbrev e₁ : J _⦋1⦌ := SSet.coherentIso.hom.edge
theorem edges_source : J.δ 1 e₀ = J.δ 1 e₁ := by
  rw [SSet.coherentIso.hom.src_eq]
  exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ' J (by decide : (1 : Fin 2) = (0 : Fin 1).succ)) _
theorem edges_ne : e₀ ≠ e₁ := by
  intro h
  have e := congrArg (fun x => J.δ (0 : Fin 2) x) h
  change J.δ 0 (J.σ 0 SSet.coherentIso.x₀) = J.δ 0 SSet.coherentIso.hom.edge at e
  rw [SSet.coherentIso.hom.tgt_eq] at e
  have r := ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self' J (by decide : (0 : Fin 2) = (0 : Fin 1).castSucc)) SSet.coherentIso.x₀
  have bad : false = true := congrArg (fun x => WalkingIso.equivBool (nerveEquiv x)) (r.symm.trans e)
  contradiction
abbrev iso := coherentNerveCompRowZeroIso.{0}.app J
def edge (e : J _⦋1⦌) : (Δ[0] : SSet.{0}) ⟶ QFH.row E 1 := SSet.yonedaEquiv.symm (iso.inv.app (op ⦋1⦌) e)
private theorem nat_edge {A B : SSet.{0}} (f : A ⟶ B) (e : A _⦋1⦌) : f.app (op ⦋0⦌) (A.δ (1 : Fin 2) e) = B.δ (1 : Fin 2) (f.app (op ⦋1⦌) e) := f.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op e
theorem edge_initial (e : J _⦋1⦌) : SSet.yonedaEquiv (edge e ≫ QFM.initial E ⦋1⦌) =
    iso.inv.app (op ⦋0⦌) (J.δ (1 : Fin 2) e) := by
  rw [QFM.initial_one,SSet.yonedaEquiv_comp]
  change ((E.δ (1 : Fin 2)).app (op ⦋0⦌)) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _)) = _
  rw [Equiv.apply_symm_apply]
  have h : (iso.inv.app (op ⦋0⦌)) (J.δ (1 : Fin 2) e) = (rowZero.obj E).map (SimplexCategory.δ (1 : Fin 2)).op (iso.inv.app (op ⦋1⦌) e) :=
    nat_edge (A := J) (B := rowZero.obj E) iso.inv e
  exact h.symm

def baseTerminal : IsTerminal X := by
  letI := coherentNerveAdjunction.{0}.rightAdjoint_preservesLimits
  exact terminalIsTerminal.isTerminalObj coherentNerve (⊤_ SSet.{0})
private theorem inj {A B : SSet.{0}} (i : A ≅ B) (n : SimplexCategory) : Function.Injective (i.inv.app (op n)) := (CategoryTheory.mono_iff_injective _).mp inferInstance
theorem notSeparated : ¬ QFM.Separated p := by
  intro h
  have h0 : edge e₀ ≫ p.app (op ⦋1⦌) = edge e₁ ≫ p.app (op ⦋1⦌) :=
    (baseTerminal.isTerminalObj ((evaluation SimplexCategoryᵒᵖ SSet).obj (op ⦋1⦌)) X).hom_ext _ _
  have h1 : edge e₀ ≫ QFM.initial E ⦋1⦌ = edge e₁ ≫ QFM.initial E ⦋1⦌ := by
    apply SSet.yonedaEquiv.injective
    rw [edge_initial,edge_initial,edges_source]
  have same := h ⦋1⦌ (edge e₀) (edge e₁) h0 h1
  have v0 := congrArg (SSet.yonedaEquiv (n := ⦋0⦌) (X := QFH.row E 1)) same
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm _) = SSet.yonedaEquiv (SSet.yonedaEquiv.symm _) at v0
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at v0
  exact edges_ne ((inj (A := rowZero.obj E) (B := J) iso ⦋1⦌) v0)
theorem notCartesian : ¬ QFN.Cartesian p := fun q => notSeparated (QFM.separated_of_pullback p q)
theorem control : IsReedyLeftFibration p ∧ ¬ QFN.Cartesian p := ⟨covariant,notCartesian⟩

#print axioms trivial
#print axioms covariant
#print axioms edges_ne
#print axioms notSeparated
#print axioms control
end
end QFO
