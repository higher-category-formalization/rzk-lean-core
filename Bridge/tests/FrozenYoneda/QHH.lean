import QHG
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHH
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X Y : BisimplicialSet.{u}} (g : X ⟶ Y) (p : E ⟶ Y) (a : Vertex X)
theorem commute {K L : SSet.{u}} (r : K ⟶ L) :
    QFM.repTest X a r ≫ QHF.carry g a L = QHF.carry g a K ≫ QFM.repTest Y (QHE.vertex g a) r := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [QFM.repTest,QHF.carry]
theorem test {K L : SSet.{u}} (r : K ⟶ L) (φ : QFL.Fam p (QHE.vertex g a) L) :
    r ≫ QHF.reindex g p a φ = QHF.reindex g p a (r ≫ φ) := by
  apply (verticalSliceMappingSpaceHomEquiv _ _ _).injective; apply Subtype.ext
  change QFL.unc (p := QHF.pb g p) (a := a) (r ≫ QHF.reindex g p a φ) = QFL.unc (QHF.reindex g p a (r ≫ φ))
  rw [QFS.unc_pre,QHF.unc,QHF.unc]
  apply pullback.hom_ext
  · rw [Category.assoc,QHF.liftFamily,QHF.liftFamily,pullback.lift_fst,pullback.lift_fst,QFS.unc_pre,
      ← Category.assoc,commute,Category.assoc]
  · rw [Category.assoc,QHF.liftFamily,QHF.liftFamily,pullback.lift_snd,pullback.lift_snd]
    simp [QFM.repTest,QFM.xf]
theorem restrict_test {K : SSet.{u}} (φ : QFL.Fam p (QHE.vertex g a) K) :
    φ ≫ QHG.restriction g p a = QHF.reindex g p a φ := by
  simpa only [QHG.restriction,Category.comp_id] using test g p a φ (𝟙 _)
#print axioms restrict_test
end
end QHH
