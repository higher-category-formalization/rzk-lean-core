import QGZ
import QGX
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QHA
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev X := QFT.X 1
abbrev E := QFT.X 0
abbrev p : E ⟶ X := QGH.endpoint 0
abbrev a := QFT.root 1
abbrev q := QFH.π X a
abbrev v1 : Vertex X := SSet.stdSimplex.obj₀Equiv.symm 1
abbrev v0 : Vertex E := SSet.stdSimplex.obj₀Equiv.symm 0
/-- The source endpoint is a point of the claimed target fiber. -/
def value : (Δ[0] : SSet.{0}) ⟶ QFN.Fiber p a :=
  pullback.lift (SSet.const v0) (𝟙 _) (by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro y
    apply SSet.stdSimplex.objEquiv.injective; rfl)
theorem no_family (φ : QFL.Fam p a (Δ[0] : SSet.{0})) : False := by
  let : IsIso q := QFT.projection_iso 1
  let v := ((inv q).app (op ⦋0⦌)).app (op ⦋0⦌) v1
  have eq : ((q.app (op ⦋0⦌)).app (op ⦋0⦌)) v = v1 := by
    have c := NatTrans.congr_app (IsIso.inv_hom_id q) (op ⦋0⦌)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app c (op ⦋0⦌)) v1
  let F := verticalSliceMappingSpaceHomEquiv p q (Δ[0] : SSet.{0}) φ
  have hc := NatTrans.congr_app (NatTrans.congr_app F.property (op ⦋0⦌)) (op ⦋0⦌)
  let t : ((covariantRepresentable X a ⊗ verticalParameter (Δ[0] : SSet.{0})).obj (op ⦋0⦌)).obj (op ⦋0⦌) :=
    (v,(SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{0}) _⦋0⦌))
  have he := congrArg (fun g : ((covariantRepresentable X a ⊗ verticalParameter (Δ[0] : SSet.{0})).obj (op ⦋0⦌)).obj (op ⦋0⦌) ⟶ Vertex X => g t) hc
  change ((p.app _).app _) _ = ((q.app _).app _) v at he
  rw [eq] at he
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg SSet.stdSimplex.obj₀Equiv he)
theorem no_lifting : ¬ (monomorphisms SSet.{0}).rlp (covariantYonedaEvaluation p a) := by
  intro h
  obtain ⟨s,_,_,_,_,_⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms h
  exact no_family (value ≫ s)
theorem not_left : ¬ IsReedyLeftFibration p := fun h => no_lifting (QGV.evaluation p h a)
#print axioms no_family
#print axioms no_lifting
#print axioms not_left
end
end QHA
