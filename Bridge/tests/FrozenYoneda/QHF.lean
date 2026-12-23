import QHE
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHF
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X Y : BisimplicialSet.{u}} (g : X ⟶ Y) (p : E ⟶ Y) (a : Vertex X)
abbrev pb := pullback.snd p g
abbrev carry (K : SSet.{u}) := QHE.rep g a ▷ verticalParameter K
theorem over (K : SSet.{u}) : carry g a K ≫ QFM.xf Y (QHE.vertex g a) K = QFM.xf X a K ≫ g := by
  simp only [carry,QFM.xf,CartesianMonoidalCategory.whiskerRight_fst_assoc,Category.assoc,QHE.projection]
theorem identity (K : SSet.{u}) : QFK.inc X a K ≫ carry g a K = QFK.inc Y (QHE.vertex g a) K := by
  unfold QFK.inc carry
  rw [CartesianMonoidalCategory.lift_whiskerRight,Category.assoc,QHE.marked]
def liftFamily {K : SSet.{u}} (φ : QFL.Fam p (QHE.vertex g a) K) :
    QFK.P X a K ⟶ pullback p g :=
  pullback.lift (carry g a K ≫ QFL.unc φ) (QFM.xf X a K) (by
    rw [Category.assoc,(verticalSliceMappingSpaceHomEquiv _ _ _ φ).property]
    exact over g a K)
def reindex {K : SSet.{u}} (φ : QFL.Fam p (QHE.vertex g a) K) : QFL.Fam (pb g p) a K :=
  (verticalSliceMappingSpaceHomEquiv _ _ _).symm ⟨liftFamily g p a φ,pullback.lift_snd _ _ _⟩
theorem unc {K : SSet.{u}} (φ : QFL.Fam p (QHE.vertex g a) K) :
    QFL.unc (reindex g p a φ) = liftFamily g p a φ :=
  congrArg Subtype.val ((verticalSliceMappingSpaceHomEquiv _ _ _).apply_symm_apply _)
def fiber : QFN.Fiber (pb g p) a ⟶ QFN.Fiber p (QHE.vertex g a) :=
  pullback.lift (pullback.fst _ _ ≫ (pullback.fst p g).app (op ⦋0⦌)) (pullback.snd _ _) (by
    rw [Category.assoc,← NatTrans.comp_app,pullback.condition,NatTrans.comp_app,
      ← Category.assoc,pullback.condition,Category.assoc,SSet.const_comp])
/-- On every test simplicial set the frozen lambda commutes with *actual*
coefficient pullback along a pointed change of base. -/
theorem beta_over {K : SSet.{u}} (φ : QFL.Fam p (QHE.vertex g a) K) (l m : Nat) :
    (reindex g p a φ ≫ QGZ.denote (pb g p) a (QGZ.original l m)) ≫ fiber g p a =
      φ ≫ QGZ.denote p (QHE.vertex g a) (QGZ.original l m) := by
  rw [QGZ.original_map,QGZ.original_map]
  apply pullback.hom_ext
  · rw [Category.assoc,fiber,pullback.lift_fst,← Category.assoc,← QFM.identityLift,← QFM.identityLift]
    rw [unc]
    let n := op ⦋0⦌
    have h : QFK.inc X a K ≫ liftFamily g p a φ ≫ pullback.fst p g = QFK.inc Y (QHE.vertex g a) K ≫ QFL.unc φ := by
      rw [liftFamily,pullback.lift_fst,← Category.assoc,identity]
    exact NatTrans.congr_app h n
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
#print axioms reindex
#print axioms beta_over
end
end QHF
