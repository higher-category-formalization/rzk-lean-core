import QGF
open CategoryTheory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGG
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- If the interval label is zero, collapse the remaining vertex to the
fixed source; if it is one, keep the original remaining vertex. -/
def cut {n : Nat} (t : ⦋n⦌ ⟶ ⦋1⦌) : ⦋n+1⦌ ⟶ ⦋n+1⦌ := SimplexCategory.Hom.mk
  ⟨Fin.cons 0 (fun k => if t.toOrderHom k = 0 then 0 else k.succ),by
   intro i j
   refine Fin.cases (fun _ => Fin.zero_le _) (fun k => ?_) i
   refine Fin.cases (fun h => False.elim ((not_le_of_gt (Fin.succ_pos k)) h)) (fun l => ?_) j
   intro h
   simp only [Fin.cons_succ]
   by_cases e : t.toOrderHom k = 0
   · simp [e]
   · have d : t.toOrderHom l ≠ 0 := by
       intro q
       have le := t.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)
       rw [q] at le
       exact e (le_antisymm le (Fin.zero_le _))
     simpa [e,d] using h⟩
theorem cut_zero {n} (t : ⦋n⦌ ⟶ ⦋1⦌) : (cut t).toOrderHom 0 = 0 := rfl
theorem cut_succ {n} (t : ⦋n⦌ ⟶ ⦋1⦌) (k : Fin (n+1)) :
    (cut t).toOrderHom k.succ = if t.toOrderHom k = 0 then 0 else k.succ := by
  change Fin.cons (α := fun _ => Fin (n+2)) 0 (fun l => if t.toOrderHom l = 0 then 0 else l.succ) k.succ = _; rw [Fin.cons_succ]
theorem cut_natural {m n} (θ : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋n⦌ ⟶ ⦋1⦌) :
    QFN.shiftMap θ ≫ cut t = cut (θ ≫ t) ≫ QFN.shiftMap θ := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change (cut t).toOrderHom ((QFN.shiftMap θ).toOrderHom 0) =
      (QFN.shiftMap θ).toOrderHom ((cut _).toOrderHom 0)
    rw [QGF.shift_zero,cut_zero,cut_zero,QGF.shift_zero]
  · change (cut t).toOrderHom ((QFN.shiftMap θ).toOrderHom k.succ) =
      (QFN.shiftMap θ).toOrderHom ((cut (θ ≫ t)).toOrderHom k.succ)
    rw [QGF.shift_succ,cut_succ,cut_succ]
    change _ = (QFN.shiftMap θ).toOrderHom (if t.toOrderHom (θ.toOrderHom k) = 0 then 0 else k.succ)
    split <;> simp_all only [QGF.shift_zero,QGF.shift_succ]
theorem cut_first {n} (t : ⦋n⦌ ⟶ ⦋1⦌) : QFN.first n ≫ cut t = QFN.first n := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; exact cut_zero t
theorem cut_one (n : Nat) : cut (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) = 𝟙 ⦋n+1⦌ := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
  refine Fin.cases rfl (fun k => ?_) j
  change (cut _).toOrderHom k.succ = k.succ
  simp only [cut_succ]; rfl
theorem cut_off (n : Nat) : cut (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) =
    SimplexCategory.const ⦋n+1⦌ ⦋n+1⦌ 0 := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
  refine Fin.cases rfl (fun k => ?_) j
  change (cut _).toOrderHom k.succ = 0
  simp only [cut_succ]; rfl

def slide (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) (t : ⦋n⦌ ⟶ ⦋1⦌) :
    QFH.row (QFH.rep X a) n ⟶ QFH.row (QFH.rep X a) n :=
  QFH.rebuild X a n _ (QFH.forgetJoin X a n ≫ X.map (cut t).op) (by
    change (_ ≫ X.map (cut t).op) ≫ X.map (QFN.first n).op = _
    rw [Category.assoc,← X.map_comp,← op_comp,cut_first]; exact QFH.forget_start _ _ _)
theorem slide_forget (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) (t : ⦋n⦌ ⟶ ⦋1⦌) :
    slide X a n t ≫ QFH.forgetJoin X a n = QFH.forgetJoin X a n ≫ X.map (cut t).op :=
  QFH.rebuild_forget _ _ _ _ _ _
theorem slide_nat (X : BisimplicialSet.{u}) (a : Vertex X) {m n : Nat} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (t : ⦋n⦌ ⟶ ⦋1⦌) :
    slide X a n t ≫ (QFH.rep X a).map θ.op = (QFH.rep X a).map θ.op ≫ slide X a m (θ ≫ t) := by
  apply QFH.cancel_forget X a m
  rw [Category.assoc,QFN.chart,← Category.assoc,slide_forget,Category.assoc,
    Category.assoc,slide_forget,← Category.assoc ((QFH.rep X a).map θ.op),QFN.chart,
    Category.assoc,← X.map_comp,← X.map_comp,← op_comp,← op_comp,cut_natural]
theorem slide_one (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    slide X a n (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) = 𝟙 _ := by
  apply QFH.cancel_forget X a n
  rw [slide_forget,cut_one,op_id,X.map_id,Category.comp_id,Category.id_comp]
theorem slide_initial_chart (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    slide X a n (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) ≫ QFH.forgetJoin X a n =
      SSet.const a ≫ X.map (SimplexCategory.isTerminalZero.from ⦋n+1⦌).op := by
  rw [slide_forget,cut_off]
  have e : SimplexCategory.const ⦋n+1⦌ ⦋n+1⦌ 0 =
      SimplexCategory.isTerminalZero.from ⦋n+1⦌ ≫ QFN.first n := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; rfl
  rw [e,op_comp,X.map_comp,← Category.assoc]
  change (QFH.forgetJoin X a n ≫ QFH.start X n) ≫ _ = _
  rw [QFH.forget_start]
#print axioms slide_nat
#print axioms slide_one
#print axioms slide_initial_chart
end
end QGG
