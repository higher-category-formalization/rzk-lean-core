import QGE
import QFN
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories AugmentedSimplexCategory
namespace QGF
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem shift_zero {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (QFN.shiftMap θ).toOrderHom 0 = 0 :=
  congrArg (fun f : ⦋0⦌ ⟶ ⦋n+1⦌ => f.toOrderHom 0) (QFN.first_prefix θ)
theorem shift_succ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m+1)) :
    (QFN.shiftMap θ).toOrderHom j.succ = (θ.toOrderHom j).succ := by
  have h := congrArg (fun f : ⦋m⦌ ⟶ ⦋n+1⦌ => f.toOrderHom j) (QFN.rest_prefix θ)
  change (QFN.shiftMap θ).toOrderHom ((0 : Fin (m+2)).succAbove j) =
    (0 : Fin (n+2)).succAbove (θ.toOrderHom j) at h
  simpa only [Fin.succAbove_zero] using h
theorem shift_sigma {n : ℕ} (i : Fin (n+1)) :
    QFN.shiftMap (SimplexCategory.σ i) = SimplexCategory.σ i.succ := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change (QFN.shiftMap (SimplexCategory.σ i)).toOrderHom 0 = i.succ.predAbove 0
    rw [shift_zero,Fin.predAbove_right_zero]
  · change (QFN.shiftMap (SimplexCategory.σ i)).toOrderHom k.succ = i.succ.predAbove k.succ
    rw [shift_succ,Fin.succ_predAbove_succ]; rfl

theorem chartDeg (X : BisimplicialSet.{u}) (a : Vertex X) {n : Nat} (j : Fin (n+1)) :
    (QFH.rep X a).σ j ≫ QFH.forgetJoin X a (n+1) = QFH.forgetJoin X a n ≫ X.σ j.succ := by
  unfold SimplicialObject.σ
  simpa only [shift_sigma] using QFN.chart X a (SimplexCategory.σ j)

theorem extra_succ_deg (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) (j : Fin (n+1)) :
    (QFH.rep X a).σ j ≫ QGE.extra X a (n+1) = QGE.extra X a n ≫ (QFH.rep X a).σ j.succ := by
  apply QFH.cancel_forget X a (n+2)
  rw [Category.assoc,QGE.extra_forget,← Category.assoc,chartDeg,Category.assoc,Category.assoc,chartDeg,
    ← Category.assoc (QGE.extra X a n),QGE.extra_forget,Category.assoc]
  exact congrArg (fun z => QFH.forgetJoin X a n ≫ z)
    (SimplicialObject.σ_comp_σ X (i := 0) (j := j.succ) (Fin.zero_le _))
theorem extra_extra (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    QGE.extra X a n ≫ QGE.extra X a (n+1) = QGE.extra X a n ≫ (QFH.rep X a).σ 0 := by
  apply QFH.cancel_forget X a (n+2)
  rw [Category.assoc,QGE.extra_forget,← Category.assoc,QGE.extra_forget,Category.assoc,Category.assoc,
    chartDeg,← Category.assoc (QGE.extra X a n),QGE.extra_forget,Category.assoc]
  exact congrArg (fun z => QFH.forgetJoin X a n ≫ z)
    (SimplicialObject.σ_comp_σ X (i := 0) (j := 0) (le_refl _))
#print axioms chartDeg
#print axioms extra_succ_deg
#print axioms extra_extra
end
end QGF
