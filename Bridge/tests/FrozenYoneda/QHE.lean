import QHC
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QHE
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Y : BisimplicialSet.{u}}
abbrev vertex (g : X ⟶ Y) (a : Vertex X) : Vertex Y := (g.app (op ⦋0⦌)).app (op ⦋0⦌) a
theorem column_vertex (g : X ⟶ Y) (a : Vertex X) (d : SimplexCategoryᵒᵖ) :
    ((horizontalColumnFunctors.flip.map g).app d).app (op ⦋0⦌) (vertexInColumn X a d) =
      vertexInColumn Y (vertex g a) d :=
  (g.app (op ⦋0⦌)).naturality_apply (SimplexCategory.isTerminalZero.from d.unop).op a
def points (g : X ⟶ Y) (a : Vertex X) : pointedColumns X a ⟶ pointedColumns Y (vertex g a) where
  app d := Under.homMk ((horizontalColumnFunctors.flip.map g).app d) (by
    change SSet.const (vertexInColumn X a d) ≫ _ = SSet.const (vertexInColumn Y (vertex g a) d)
    rw [SSet.const_comp]; exact congrArg (fun v => SSet.const v) (column_vertex g a d))
  naturality d e r := Under.UnderMorphism.ext ((horizontalColumnFunctors.flip.map g).naturality r)
def rep (g : X ⟶ Y) (a : Vertex X) : covariantRepresentable X a ⟶ covariantRepresentable Y (vertex g a) :=
  horizontalColumnFunctors.flip.map (whiskerRight (points g a) (joinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc))
theorem projection (g : X ⟶ Y) (a : Vertex X) : rep g a ≫ QFH.π Y (vertex g a) = QFH.π X a ≫ g := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d
  exact NatTrans.congr_app (((joinExtensionsArrow Δ[0]).map ((points g a).app d)).w) n
theorem identity (g : X ⟶ Y) (a : Vertex X) :
    vertex (rep g a) (covariantRepresentableIdentity X a) = covariantRepresentableIdentity Y (vertex g a) := by
  apply Under.UnderMorphism.ext
  change SSet.const (vertexInColumn X a (op ⦋0⦌)) ≫ (horizontalColumnFunctors.flip.map g).app (op ⦋0⦌) =
    SSet.const (vertexInColumn Y (vertex g a) (op ⦋0⦌))
  rw [SSet.const_comp]; exact congrArg (fun v => SSet.const v) (column_vertex g a (op ⦋0⦌))
theorem marked (g : X ⟶ Y) (a : Vertex X) :
    covariantRepresentableIdentityMap X a ≫ rep g a =
      covariantRepresentableIdentityMap Y (vertex g a) := by
  apply (vertexMapEquiv _).injective
  let t : Vertex vertexObject.{u} := SSet.stdSimplex.obj₀Equiv.symm 0
  rw [vertexMapEquiv_eq_app _ _ t]
  change vertex (rep g a) (((covariantRepresentableIdentityMap X a).app (op ⦋0⦌)).app (op ⦋0⦌) t) = _
  rw [← vertexMapEquiv_eq_app, covariantRepresentableIdentityMap, Equiv.apply_symm_apply,
    covariantRepresentableIdentityMap, Equiv.apply_symm_apply, identity]
#print axioms projection
#print axioms marked
end
end QHE
