import QHL
import QHM
import QGW
import QGZ
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHN
noncomputable section
set_option backward.isDefEq.respectTransparency false
def bd {X : SSet.{0}} (x : X _⦋0⦌) : (∂Δ[2] : SSet.{0}) ⟶ (SSet.Subcomplex.ofSimplex x : SSet.{0}) :=
  SSet.const ⟨x,SSet.Subcomplex.mem_ofSimplex_obj _⟩
abbrev R {X : SSet.{0}} (x : X _⦋0⦌) := SSet.RelativeMorphism (SSet.boundary 2) (SSet.Subcomplex.ofSimplex x) (bd x)
abbrev C {X : SSet.{0}} (x : X _⦋0⦌) := SSet.RelativeMorphism.HomotopyClass (SSet.boundary 2) (SSet.Subcomplex.ofSimplex x) (bd x)
variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} (u : X ⟶ Y) (h : u.app _ x = y)
def post (f : R x) : R y := f.comp (SSet.RelativeMorphism.ofSimplex₀ u x y h) (by simp [bd])
def postClass : C x → C y :=
  Quot.lift (fun f => (post u h f).homotopyClass) (fun _ _ ⟨H⟩ =>
    (H.postcomp (SSet.RelativeMorphism.ofSimplex₀ u x y h) (by simp [bd])).eq)
abbrev base : QHM.F _⦋0⦌ := QHM.i.app _ QHL.pt
theorem based : QHM.r.app _ base = QHL.pt :=
  ConcreteCategory.congr_hom (NatTrans.congr_app QHM.retr _) _
def lift (f : QHL.R) : R base := post QHM.i rfl f
theorem drop_lift (f : QHL.R) : post QHM.r based (lift f) = f := by
  apply SSet.RelativeMorphism.ext
  change (f.map ≫ QHM.i) ≫ QHM.r = f.map
  rw [Category.assoc,QHM.retr,Category.comp_id]
theorem distinct : (lift QHL.gen).homotopyClass ≠ (lift QHL.trivial).homotopyClass := by
  intro e
  have z := congrArg (postClass QHM.r based) e
  change (post QHM.r based (lift QHL.gen)).homotopyClass = (post QHM.r based (lift QHL.trivial)).homotopyClass at z
  rw [drop_lift,drop_lift] at z
  exact QHL.distinct z
abbrev A := QGZ.A QHM.p QHM.a
def ev (l m : Nat) : A ⟶ QHM.F := QGZ.denote QHM.p QHM.a (QGZ.original l m)
/-- The frozen lambda is actually tested on two different sphere classes in
the real space of families, not on two representatives in a standalone Kan
complex. Its images are distinct in the strict fiber over the walking arrow. -/
theorem detected (l m : ℕ) : ∃ (w : A _⦋0⦌) (hw : (ev l m).app _ w = base)
    (α β : R w), α.homotopyClass ≠ β.homotopyClass ∧
      (post (ev l m) hw α).homotopyClass ≠ (post (ev l m) hw β).homotopyClass := by
  obtain ⟨s,_H,hs,_,_,_⟩ := QGW.inverse QHM.p QHM.left QHM.a l m
  have he : s ≫ ev l m = 𝟙 _ := by
    rw [ev,QGZ.original_map]
    rw [QFG.map_eq] at hs
    exact hs
  let w := s.app _ base
  have hw : (ev l m).app _ w = base :=
    ConcreteCategory.congr_hom (NatTrans.congr_app he _) base
  let α := post s (y := w) rfl (lift QHL.gen)
  let β := post s (y := w) rfl (lift QHL.trivial)
  have hsph (f : R base) : post (ev l m) hw (post s (y := w) rfl f) = f := by
    apply SSet.RelativeMorphism.ext
    change (f.map ≫ s) ≫ ev l m = f.map
    rw [Category.assoc,he,Category.comp_id]
  have hdiff : (post (ev l m) hw α).homotopyClass ≠ (post (ev l m) hw β).homotopyClass := by
    dsimp only [α,β]; rw [hsph,hsph]; exact distinct
  exact ⟨w,hw,α,β,fun h => hdiff (congrArg (postClass (ev l m) hw) h),hdiff⟩
#print axioms distinct
#print axioms detected
end
end QHN
