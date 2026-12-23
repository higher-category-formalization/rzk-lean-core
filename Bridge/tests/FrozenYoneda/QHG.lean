import QHF
import QGW
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.MonoidalCategory MorphismProperty Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QHG
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X Y : BisimplicialSet.{u}} (g : X ⟶ Y) (p : E ⟶ Y) (a : Vertex X)
theorem left (hp : IsReedyLeftFibration p) : IsReedyLeftFibration (QHF.pb g p) := by
  let h := IsPullback.of_hasPullback p g
  refine ⟨isReedyFibration_of_isPullback h hp.1,?_⟩
  intro n
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_relativeHorizontalRestriction_of_isPullback h (horizontalInitialVertex n)) (hp.2 n)
theorem actual_fiber_iso : IsIso (QHF.fiber g p a) := by
  let n := op ⦋0⦌
  let z := SSet.const (X := (Δ[0] : SSet.{u})) a
  have h : IsPullback ((pullback.fst p g).app n) ((QHF.pb g p).app n) (p.app n) (g.app n) :=
    QHC.row.{u}.map_isPullback (IsPullback.of_hasPullback p g)
  have h' := (IsPullback.of_hasPullback ((QHF.pb g p).app n) z).paste_horiz h
  have e : z ≫ g.app n = SSet.const (QHE.vertex g a) := SSet.const_comp _ _
  rw [e] at h'
  have eq : QHF.fiber g p a = h'.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [IsPullback.isoPullback_hom_fst]; exact pullback.lift_fst _ _ _
    · rw [IsPullback.isoPullback_hom_snd]; exact pullback.lift_snd _ _ _
  rw [eq]; infer_instance
abbrev restriction : QGZ.A p (QHE.vertex g a) ⟶ QGZ.A (QHF.pb g p) a :=
  QHF.reindex g p a (𝟙 _)
theorem square (l m : Nat) :
    (restriction g p a ≫ QGZ.denote (QHF.pb g p) a (QGZ.original l m)) ≫ QHF.fiber g p a =
      QGZ.denote p (QHE.vertex g a) (QGZ.original l m) := by
  simpa only [Category.id_comp] using QHF.beta_over g p a (𝟙 _) l m
/-- Substitution along an arbitrary pointed base map induces an isomorphism
on derived spaces of represented families for Reedy-left coefficients. -/
theorem restriction_equivalence (hp : IsReedyLeftFibration p) :
    IsIso (toKanHomotopyCategory.map (restriction g p a)) := by
  let e := QGZ.denote p (QHE.vertex g a) (QGZ.original 0 0)
  let d := QGZ.denote (QHF.pb g p) a (QGZ.original 0 0)
  let h := QHF.fiber g p a
  let r := restriction g p a
  have ev {V W : BisimplicialSet.{u}} (f : V ⟶ W) (hf : IsReedyLeftFibration f) (z : Vertex W) :
      IsIso (toKanHomotopyCategory.map (QGZ.denote f z (QGZ.original 0 0))) := by
    rw [QGZ.original_map]; exact isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms (QGV.evaluation f hf z))
  let : IsIso (toKanHomotopyCategory.map e) := ev _ hp _
  let : IsIso (toKanHomotopyCategory.map d) := ev _ (left g p hp) _
  let : IsIso h := actual_fiber_iso g p a
  have eq : r ≫ d ≫ h = e := (Category.assoc _ _ _).symm.trans (square g p a 0 0)
  have eq' : toKanHomotopyCategory.map r ≫ toKanHomotopyCategory.map (d ≫ h) =
      toKanHomotopyCategory.map e := by rw [← Functor.map_comp,eq]
  let : IsIso (toKanHomotopyCategory.map (d ≫ h)) := by rw [Functor.map_comp]; infer_instance
  exact IsIso.of_isIso_fac_right eq'
#print axioms left
#print axioms actual_fiber_iso
#print axioms restriction_equivalence
end
end QHG
