import QGI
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
/-- The actual fixed-source identity is a retract *as an arrow* of the marked
horizontal initial-endpoint cylinder on that same identity. -/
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
#print axioms retract
end
end QGJ
