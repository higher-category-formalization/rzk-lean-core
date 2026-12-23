import QFK
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGE
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- Prefix the fixed initial vertex in every horizontal degree of the actual join chart.
This construction is a morphism of vertical simplicial sets, not just a map on vertices. -/
def extra (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    QFH.row (QFH.rep X a) n ⟶ QFH.row (QFH.rep X a) (n+1) :=
  QFH.rebuild X a (n+1) _ (QFH.forgetJoin X a n ≫ X.σ (0 : Fin (n+2))) (by
    have h : X.σ (0 : Fin (n+2)) ≫ QFH.start X (n+1) = QFH.start X n := by
      change X.map _ ≫ X.map _ = X.map _
      rw [← X.map_comp]
      congr 1
    rw [Category.assoc,h,QFH.forget_start])
theorem extra_forget (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    extra X a n ≫ QFH.forgetJoin X a (n+1) = QFH.forgetJoin X a n ≫ X.σ 0 :=
  QFH.rebuild_forget _ _ _ _ _ _
theorem extra_zero_face (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    extra X a n ≫ (QFH.rep X a).δ (0 : Fin (n+2)) = 𝟙 _ := by
  apply QFH.cancel_forget X a n
  rw [Category.assoc,QFK.chartFace,← Category.assoc,extra_forget,Category.assoc,Category.id_comp]
  rw [SimplicialObject.δ_comp_σ_succ' X (show (0 : Fin (n+2)).succ = (0 : Fin (n+2)).succ from rfl),Category.comp_id]
theorem extra_succ_face (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) (j : Fin (n+2)) :
    extra X a (n+1) ≫ (QFH.rep X a).δ j.succ = (QFH.rep X a).δ j ≫ extra X a n := by
  apply QFH.cancel_forget X a (n+1)
  rw [Category.assoc,QFK.chartFace,← Category.assoc,extra_forget,
    Category.assoc,Category.assoc,extra_forget,← Category.assoc ((QFH.rep X a).δ j),QFK.chartFace,Category.assoc]
  exact congrArg (fun z => QFH.forgetJoin X a (n+1) ≫ z)
    (SimplicialObject.δ_comp_σ_of_gt X (i := j.succ) (j := (0 : Fin (n+2))) (by exact Fin.succ_pos j))
theorem extra_aug (X : BisimplicialSet.{u}) (a : Vertex X) :
    extra X a 0 ≫ (QFH.rep X a).δ (1 : Fin 2) = (QFH.idSection a _).val := QFK.source X a
#print axioms extra_zero_face
#print axioms extra_succ_face
#print axioms extra_aug
end
end QGE
