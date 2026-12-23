import NativeYonedaA

/-! Native simplicial proof of the covariant Yoneda evaluation lifting property. -/
namespace NativeYoneda

section
open CategoryTheory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGG
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable section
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
end
end QGG
end

section
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGH
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
abbrev I := verticallyDiscrete.obj (Δ[1] : SSet.{u})
abbrev R (X : BisimplicialSet.{u}) (a : Vertex X) := QFH.rep X a

def evaluate (J : Type u) (E : SSet.{u}) (F : J → (E ⟶ E)) :
    (Functor.const SimplexCategoryᵒᵖ).obj J ⊗ E ⟶ E where
  app d := ↾fun p => (F p.1).app d p.2
  naturality _ _ r := ConcreteCategory.hom_ext _ _ (fun p => (F p.1).naturality_apply r p.2)
def rowH (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    (I ⊗ R X a).obj (op ⦋n⦌) ⟶ (R X a).obj (op ⦋n⦌) :=
  evaluate ((Δ[1] : SSet.{u}) _⦋n⦌) ((R X a).obj (op ⦋n⦌))
    (fun t => QGG.slide X a n (SSet.stdSimplex.objEquiv t))

def H (X : BisimplicialSet.{u}) (a : Vertex X) : I ⊗ R X a ⟶ R X a where
  app b := rowH X a b.unop.len
  naturality b c f := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨t,s⟩
    let θ := f.unop
    have q := congrArg (fun g : (R X a).obj b ⟶ (R X a).obj c => g.app d s)
      (QGG.slide_nat X a θ (SSet.stdSimplex.objEquiv t))
    exact q.symm

abbrev endpoint (i : Fin 2) : vertexObject.{u} ⟶ I :=
  verticallyDiscrete.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
def atEnd (Y : BisimplicialSet.{u}) (i : Fin 2) : Y ⟶ I ⊗ Y :=
  CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from Y ≫ endpoint i) (𝟙 _)
theorem selected (Y : BisimplicialSet.{u}) (n : Nat) (d : SimplexCategoryᵒᵖ) (s : (Y.obj (op ⦋n⦌)).obj d) (i : Fin 2) :
    SSet.stdSimplex.objEquiv ((((atEnd Y i).app (op ⦋n⦌)).app d s).1) = SimplexCategory.const ⦋n⦌ ⦋1⦌ i := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; rfl
theorem H_endpoint (X : BisimplicialSet.{u}) (a : Vertex X) (i : Fin 2) (n : Nat) :
    (atEnd (R X a) i ≫ H X a).app (op ⦋n⦌) = QGG.slide X a n (SimplexCategory.const ⦋n⦌ ⦋1⦌ i) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
  change (QGG.slide _ _ _ (SSet.stdSimplex.objEquiv ((((atEnd _ i).app _).app d s).1))).app d s = _
  rw [selected]
theorem H_one (X : BisimplicialSet.{u}) (a : Vertex X) : atEnd (R X a) 1 ≫ H X a = 𝟙 _ := by
  apply NatTrans.ext; funext b; exact (H_endpoint X a 1 b.unop.len).trans (QGG.slide_one X a b.unop.len)
theorem H_zero_chart (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    (atEnd (R X a) 0 ≫ H X a).app (op ⦋n⦌) ≫ QFH.forgetJoin X a n =
       SSet.const a ≫ X.map (SimplexCategory.isTerminalZero.from ⦋n+1⦌).op := by
  rw [H_endpoint,QGG.slide_initial_chart]

end
end QGH
end

section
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
end
end QGI
end

section
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGJ
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev j {X : BisimplicialSet.{u}} (a : Vertex X) := covariantRepresentableIdentityMap X a
abbrev cell {X : BisimplicialSet.{u}} (a : Vertex X) :=
  Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) (QGH.endpoint 0) (j a)
theorem at_nat {Y Z : BisimplicialSet.{u}} (f : Y ⟶ Z) (i : Fin 2) :
    QGH.atEnd Y i ≫ (QGH.I ◁ f) = f ≫ QGH.atEnd Z i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [QGH.atEnd,Category.assoc,CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc,vertexObjectIsTerminal.hom_ext (f ≫ _) (vertexObjectIsTerminal.from Y)]
  · simp [QGH.atEnd]
theorem fixed_leg {X : BisimplicialSet.{u}} (a : Vertex X) :
    QGH.I ◁ j a ≫ QGH.H X a = vertexObjectIsTerminal.from _ ≫ j a := by
  let Y := QGH.I.{u} ⊗ vertexObject.{u}
  have h : QGH.I ◁ j a = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
      (QGI.anchor Y X a) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [CartesianMonoidalCategory.whiskerLeft_snd,CartesianMonoidalCategory.lift_snd]
      rw [show j a = QGI.anchor vertexObject X a from (QGI.anchor_id X a).symm,QGI.anchor_pre]
  rw [h,QGI.fix,show j a = QGI.anchor vertexObject X a from (QGI.anchor_id X a).symm,QGI.anchor_pre]
theorem endpoint_leg {X : BisimplicialSet.{u}} (a : Vertex X) :
    (QGH.endpoint 0 ▷ QFH.rep X a) ≫ QGH.H X a = vertexObjectIsTerminal.from _ ≫ j a := by
  let A := QFH.rep X a
  let s := CartesianMonoidalCategory.snd vertexObject A
  have h : QGH.endpoint 0 ▷ A = s ≫ QGH.atEnd A 0 := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.whiskerRight_fst,Category.assoc]
      change _ = s ≫ CartesianMonoidalCategory.lift _ _ ≫ CartesianMonoidalCategory.fst _ _
      rw [CartesianMonoidalCategory.lift_fst,← Category.assoc]
      exact congrArg (fun f => f ≫ QGH.endpoint 0) (vertexObjectIsTerminal.hom_ext _ _)
    · simp [s,QGH.atEnd]
  rw [h,Category.assoc,QGI.H_zero,← Category.assoc]; congr 1; apply vertexObjectIsTerminal.hom_ext

def retract {X : BisimplicialSet.{u}} (a : Vertex X) : RetractArrow (j a) (cell a).ι where
  i := Arrow.homMk (QGH.atEnd vertexObject 1 ≫ (cell a).inl) (QGH.atEnd _ 1) (by
    change (QGH.atEnd vertexObject 1 ≫ (cell a).inl) ≫ (cell a).ι = j a ≫ QGH.atEnd _ 1
    rw [Category.assoc,(cell a).inl_ι]; exact at_nat (j a) 1)
  r := Arrow.homMk (vertexObjectIsTerminal.from _) (QGH.H X a) (by
    change vertexObjectIsTerminal.from _ ≫ j a = (cell a).ι ≫ QGH.H X a
    apply (cell a).hom_ext
    · rw [← Category.assoc (cell a).inl (cell a).ι,(cell a).inl_ι]
      change _ = QGH.I ◁ j a ≫ QGH.H X a
      rw [fixed_leg,← Category.assoc]; exact congrArg (fun f => f ≫ j a) (vertexObjectIsTerminal.hom_ext _ _)
    · rw [← Category.assoc (cell a).inr (cell a).ι,(cell a).inr_ι]
      change _ = QGH.endpoint 0 ▷ QFH.rep X a ≫ QGH.H X a
      rw [endpoint_leg,← Category.assoc]; exact congrArg (fun f => f ≫ j a) (vertexObjectIsTerminal.hom_ext _ _))
  retract := by
    apply Arrow.hom_ext
    · apply vertexObjectIsTerminal.hom_ext
    · exact QGH.H_one X a
end
end QGJ
end

section
open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite
open scoped Simplicial MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGK
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev V (K : SSet.{u}) := verticalParameter K
def pad (K : SSet.{u}) : V K ≅ vertexObject ⊗ V K := by
  refine ⟨CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from _) (𝟙 _),
    CartesianMonoidalCategory.snd vertexObject (V K),CartesianMonoidalCategory.lift_snd _ _,?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,CartesianMonoidalCategory.lift_fst,Category.id_comp]
    exact vertexObjectIsTerminal.hom_ext _ _
  · simp
theorem pad_j {X : BisimplicialSet.{u}} (a : Vertex X) (K : SSet.{u}) :
    (pad K).hom ≫ (QGJ.j a ▷ V K) = QFK.inc X a K := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [pad,QFK.inc,QGJ.j]
theorem pad_r {K L : SSet.{u}} (r : K ⟶ L) :
    QFM.vreindex r ≫ (pad L).hom = (pad K).hom ≫ vertexObject ◁ QFM.vreindex r := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [pad,Category.assoc,CartesianMonoidalCategory.whiskerLeft_fst,CartesianMonoidalCategory.lift_fst]
    apply vertexObjectIsTerminal.hom_ext
  · simp [pad]
theorem rep_r {X : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L) :
    QFM.repTest X a r = QFH.rep X a ◁ QFM.vreindex r := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [QFM.repTest]
def shape {X : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L) :
    Arrow.mk (QFR.unionMap a r) ≅ (Arrow.mk (QGJ.j a) □ Arrow.mk (QFM.vreindex r)) := by
  let I := QFK.inc X a K
  let V' := QFM.vreindex r
  let B := IsPushout.of_hasPushout I V'
  let C := Functor.PushoutObjObj.ofHasPushout (curriedTensor _) (QGJ.j a) V'
  have P : IsPushout (QGJ.j a ▷ V K) (vertexObject ◁ V')
      (pushout.inl I V') ((pad L).inv ≫ pushout.inr I V') := by
    simpa only [Iso.refl_inv,Category.id_comp] using
      B.of_iso (pad K) (Iso.refl _) (pad L) (Iso.refl _)
        (show I ≫ (Iso.refl _).hom = _ from (Category.comp_id I).trans (pad_j a K).symm)
        (pad_r r) (by simp) (by simp)
  refine Arrow.isoMk P.isoPushout (Iso.refl _) ?_
  apply P.hom_ext
  · rw [P.inl_isoPushout_hom_assoc]
    change C.inl ≫ C.ι = (pushout.inl I V' ≫ _) ≫ (Iso.refl _).hom
    rw [C.inl_ι,Iso.refl_hom,Category.comp_id]
    change (QFH.rep X a ◁ V') = pushout.inl I V' ≫ QFR.unionMap a r
    exact (rep_r a r).symm.trans (B.inl_desc _ _ _).symm
  · rw [P.inr_isoPushout_hom_assoc]
    change C.inr ≫ C.ι = (((pad L).inv ≫ pushout.inr I V') ≫ _) ≫ (Iso.refl _).hom
    rw [C.inr_ι,Iso.refl_hom,Category.comp_id,Category.assoc]
    change (QGJ.j a ▷ V L) = (pad L).inv ≫ pushout.inr I V' ≫ QFR.unionMap a r
    rw [show pushout.inr I V' ≫ QFR.unionMap a r = QFK.inc X a L from B.inr_desc _ _ _,← pad_j,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

def cylinderRetract {X : BisimplicialSet.{u}} (a : Vertex X) {K L : SSet.{u}} (r : K ⟶ L) :
    RetractArrow (QFR.unionMap a r) ((Arrow.mk (QGH.endpoint 0) □ Arrow.mk (QFR.unionMap a r)).hom) := by
  let A := Arrow.mk (QGH.endpoint.{u} 0)
  let B := Arrow.mk (QGJ.j a)
  let D := Arrow.mk (QFM.vreindex r)
  let F := Arrow.pushoutProduct.flip.obj D
  let hr : Retract (F.obj B) (F.obj (A □ B)) := Retract.map (QGJ.retract a) F
  exact (Retract.ofIso (shape a r)).trans (hr.trans
    ((Retract.ofIso (Arrow.PushoutProduct.associator A B D)).trans
      (Retract.ofIso ((Arrow.pushoutProduct.obj A).mapIso (shape a r).symm))))
end
end QGK
end

section
open CategoryTheory Limits Opposite MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGL
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : BisimplicialSet.{u}} (p : E ⟶ X) {A B C : SSet.{u}} (i : A ⟶ B) (j : B ⟶ C)
abbrev mapE (D : SSet.{u}) := horizontalWeightedLimitMap p D
abbrev T {U V : SSet.{u}} (k : U ⟶ V) := relativeHorizontalRestrictionTarget p k
abbrev F {U V : SSet.{u}} (k : U ⟶ V) := pullback.fst (mapE p U) (horizontalRestriction X k)
abbrev S {U V : SSet.{u}} (k : U ⟶ V) := pullback.snd (mapE p U) (horizontalRestriction X k)
def down : T p j ⟶ T p (i ≫ j) := pullback.lift (F p j ≫ horizontalRestriction E i) (S p j) (by
  rw [Category.assoc,show horizontalRestriction E i ≫ mapE p A = mapE p B ≫ horizontalRestriction X i from ((horizontalRestrictionNatTrans i).naturality p).symm,← Category.assoc,pullback.condition,Category.assoc,horizontalRestriction_comp])
def across : T p (i ≫ j) ⟶ T p i := pullback.lift (F p (i ≫ j)) (S p (i ≫ j) ≫ horizontalRestriction X j) (by
  rw [pullback.condition,Category.assoc]
  exact congrArg (fun k => S p (i ≫ j) ≫ k) (horizontalRestriction_comp X i j))
theorem pair : IsPullback (F p j) (down p i j) (relativeHorizontalRestriction p i) (across p i j) := by
  apply IsPullback.mk'
  · apply pullback.hom_ext
    · simp [down,across,F,Category.assoc]
    · simp [down,across,S,F,Category.assoc,pullback.condition]
  · intro Z f g h k; apply pullback.hom_ext
    · exact h
    · have q := k =≫ S p (i ≫ j)
      simpa [down,S,Category.assoc] using q
  · intro Z f g h
    have hE := h =≫ F p i
    have hX := h =≫ S p i
    have Eeq : f ≫ horizontalRestriction E i = g ≫ F p (i ≫ j) := by
      simpa [across,F,Category.assoc] using hE
    have Xeq : f ≫ mapE p B = (g ≫ S p (i ≫ j)) ≫ horizontalRestriction X j := by
      simpa [across,S,Category.assoc] using hX
    let k := pullback.lift f (g ≫ S p (i ≫ j)) Xeq
    refine ⟨k,pullback.lift_fst _ _ _,?_⟩
    apply pullback.hom_ext <;> simp [k,down,F,S,Category.assoc,Eeq]
theorem factor : relativeHorizontalRestriction p j ≫ down p i j = relativeHorizontalRestriction p (i ≫ j) := by
  apply pullback.hom_ext
  · simp [down,F,Category.assoc,horizontalRestriction_comp]
  · simp [down,S,Category.assoc]

theorem cancel (hp : IsReedyFibration p) [Mono j]
    (hi : (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p i))
    (hij : (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p (i ≫ j))) :
    (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p j) := by
  have hKan := (SSet.modelCategoryQuillen.fibration_iff _).1
    ((isReedyFibration_iff_relativeHorizontalRestriction_mono p).1 hp j)
  change (fibrations SSet.{u}) (relativeHorizontalRestriction p j) at hKan
  rw [kanFibrations_eq_left_inf_right] at hKan
  exact rlp_monomorphisms_of_rightFibrations_of_rlp_comp _ _ hKan.2
    ((monomorphisms SSet.{u}).rlp.of_isPullback (pair p i j) hi)
    ((factor p i j).symm ▸ hij)
end
end QGL
end

end NativeYoneda
