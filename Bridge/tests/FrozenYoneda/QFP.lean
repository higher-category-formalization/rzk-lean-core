import QFN
open CategoryTheory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFP
noncomputable section
abbrev X := QFF.Control.X
abbrev E := constantDiscrete Unit
abbrev top (n : SimplexCategory) : (Δ[1] : SSet.{0}).obj (op n) :=
  SSet.stdSimplex.objMk (OrderHom.const _ (1 : Fin 2))
def p : E ⟶ X where
  app n := SSet.const (top n.unop)
  naturality i j f := by ext k a; apply SSet.stdSimplex.objEquiv.injective; rfl
theorem pin (n : SimplexCategory) (s : (Δ[1] : SSet.{0}).obj (op n))
    (h : SSet.stdSimplex.asOrderHom s 0 = 1) : s = top n := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext; funext k
  change SSet.stdSimplex.asOrderHom s k = 1
  have le := (SSet.stdSimplex.asOrderHom s).monotone (show (0 : Fin (n.len+1)) ≤ k from Fin.zero_le _)
  rw [h] at le
  exact le_antisymm (Fin.le_last _) le
theorem cart : QFN.Cartesian p := by
  intro n
  apply IsPullback.mk' (p.naturality (SimplexCategory.const ⦋0⦌ n 0).op).symm
  · intro T f g _ _
    ext d t
    exact @Subsingleton.elim Unit _ _ _
  · intro T a b h
    refine ⟨b,?_,?_⟩
    · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
      change top n = a.app d t
      apply Eq.symm
      apply pin n
      have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h d) t
      exact congrArg (fun x => SSet.stdSimplex.asOrderHom x 0) hv
    · exact Category.comp_id _
theorem no_zero (w : Vertex E) : (p.app (op ⦋0⦌)).app (op ⦋0⦌) w ≠ QFF.Control.j 0 := by
  intro h
  have hh := congrArg SSet.stdSimplex.obj₀Equiv h
  exact (by decide : (1 : Fin 2) ≠ 0) hh
theorem hits_one : ∃ w : Vertex E, (p.app (op ⦋0⦌)).app (op ⦋0⦌) w = QFF.Control.j 1 :=
  ⟨(),rfl⟩
theorem varying : (¬ ∃ w : Vertex E, (p.app (op ⦋0⦌)).app (op ⦋0⦌) w = QFF.Control.j 0) ∧
    (∃ w : Vertex E, (p.app (op ⦋0⦌)).app (op ⦋0⦌) w = QFF.Control.j 1) :=
  ⟨fun ⟨w,h⟩ => no_zero w h,hits_one⟩
theorem evaluation (a : Vertex X) : IsIso (covariantYonedaEvaluation p a) := QFN.yoneda_iso p cart a
#print axioms pin
#print axioms cart
#print axioms varying
#print axioms evaluation
end
end QFP
