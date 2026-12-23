import QGH
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGI
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev T (n : Nat) := SimplexCategory.isTerminalZero.from ⦋n+1⦌
def row (Y X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) : QFH.row Y n ⟶ QFH.row (QFH.rep X a) n :=
  QFH.rebuild X a n _ (SSet.const a ≫ X.map (T n).op) (by
    change (_ ≫ X.map (T n).op) ≫ X.map (QFN.first n).op = _
    rw [Category.assoc,← X.map_comp,← op_comp]
    have h : QFN.first n ≫ T n = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
    rw [h,op_id,X.map_id,Category.comp_id])
theorem read (Y X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    row Y X a n ≫ QFH.forgetJoin X a n = SSet.const a ≫ X.map (T n).op := QFH.rebuild_forget _ _ _ _ _ _
def anchor (Y X : BisimplicialSet.{u}) (a : Vertex X) : Y ⟶ QFH.rep X a where
  app n := row Y X a n.unop.len
  naturality i j f := by
    have hc : (QFH.rep X a).map f ≫ QFH.forgetJoin X a j.unop.len = QFH.forgetJoin X a i.unop.len ≫ X.map (QFN.shiftMap f.unop).op := QFN.chart X a f.unop
    apply QFH.cancel_forget X a j.unop.len
    rw [Category.assoc,read,← Category.assoc,SSet.comp_const,Category.assoc,hc,
      ← Category.assoc (row Y X a _),read,Category.assoc,← X.map_comp,← op_comp]
    congr 3
theorem anchor_pre {Y Z X : BisimplicialSet.{u}} (f : Y ⟶ Z) (a : Vertex X) :
    f ≫ anchor Z X a = anchor Y X a := by
  apply NatTrans.ext; funext i
  apply QFH.cancel_forget X a i.unop.len
  change (f.app i ≫ row Z X a i.unop.len) ≫ _ = row Y X a i.unop.len ≫ _
  rw [Category.assoc,read,read,← Category.assoc,SSet.comp_const]
theorem anchor_id (X : BisimplicialSet.{u}) (a : Vertex X) :
    anchor vertexObject X a = covariantRepresentableIdentityMap X a := by
  apply (vertexMapEquiv _).injective
  rw [covariantRepresentableIdentityMap,Equiv.apply_symm_apply]
  let z := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  rw [vertexMapEquiv_eq_app _ _ z]
  apply (covariantRepresentableObjEquiv X a 0 _).injective
  apply Subtype.ext
  rw [← QFE.columnId_zero,QFE.columnId_read]
  have h := congrArg (fun f : vertexObject.obj (op ⦋0⦌) ⟶ QFH.row X 1 => f.app (op ⦋0⦌) z)
    (read vertexObject X a 0)
  rw [show T 0 = SimplexCategory.σ (0 : Fin 1) from SimplexCategory.isTerminalZero.hom_ext _ _] at h
  refine h.trans ?_
  change (X.σ 0).app (op ⦋0⦌) ((SSet.const a : vertexObject.obj (op ⦋0⦌) ⟶ QFH.row X 0).app _ z) = _
  apply congrArg ((X.σ 0).app (op ⦋0⦌))
  change (X.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = (X.obj (op ⦋0⦌)).map (SimplexCategory.isTerminalZero.from ⦋0⦌).op a
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = SimplexCategory.isTerminalZero.from ⦋0⦌ from SimplexCategory.isTerminalZero.hom_ext _ _]

theorem H_zero (X : BisimplicialSet.{u}) (a : Vertex X) : QGH.atEnd (QFH.rep X a) 0 ≫ QGH.H X a =
    vertexObjectIsTerminal.from (QFH.rep X a) ≫ covariantRepresentableIdentityMap X a := by
  rw [← anchor_id,anchor_pre]
  apply NatTrans.ext; funext i
  apply QFH.cancel_forget X a i.unop.len
  exact (QGH.H_zero_chart X a i.unop.len).trans (read _ X a _).symm

/-- Every interval label fixes the marked identity, in every bidegree. -/
theorem fix {Y X : BisimplicialSet.{u}} (a : Vertex X) (u : Y ⟶ QGH.I) :
    CartesianMonoidalCategory.lift u (anchor Y X a) ≫ QGH.H X a = anchor Y X a := by
  apply NatTrans.ext; funext i
  apply QFH.cancel_forget X a i.unop.len
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
  let t := SSet.stdSimplex.objEquiv ((u.app i).app d y)
  have s := congrArg (fun f : (QFH.rep X a).obj i ⟶ QFH.row X (i.unop.len+1) =>
      f.app d (((anchor Y X a).app i).app d y)) (QGG.slide_forget X a i.unop.len t)
  have w := congrArg (fun f : Y.obj i ⟶ QFH.row X (i.unop.len+1) => f.app d y) (read Y X a i.unop.len)
  change ((QFH.forgetJoin X a i.unop.len).app d) (((QGG.slide X a i.unop.len t).app d) (((anchor Y X a).app i).app d y)) =
    ((QFH.forgetJoin X a i.unop.len).app d) (((anchor Y X a).app i).app d y)
  change ((QFH.forgetJoin X a i.unop.len).app d) (((QGG.slide X a i.unop.len t).app d) _) = _ at s
  rw [s]
  change (X.map (QGG.cut t).op).app d (((QFH.forgetJoin X a i.unop.len).app d) _) = _
  change ((QFH.forgetJoin X a i.unop.len).app d) (((anchor Y X a).app i).app d y) =
    (X.map (T i.unop.len).op).app d ((SSet.const a).app d y) at w
  rw [w]
  have h : X.map (T i.unop.len).op ≫ X.map (QGG.cut t).op = X.map (T i.unop.len).op := by
    rw [← X.map_comp,← op_comp,show QGG.cut t ≫ T i.unop.len = T i.unop.len from SimplexCategory.isTerminalZero.hom_ext _ _]
  exact congrArg (fun g => (g : QFH.row X 0 ⟶ QFH.row X _).app d ((SSet.const a).app d y)) h
#print axioms H_zero
#print axioms fix
end
end QGI
