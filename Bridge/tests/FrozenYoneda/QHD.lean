import QHC
import QGW
open CategoryTheory CategoryTheory.Functor Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QHD
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : BisimplicialSet.{u}}
def left : ObjectProperty (Over X) := fun p => IsReedyLeftFibration p.hom
abbrev source (a : Vertex X) := left.ι ⋙ QHC.families a ⋙ toKanHomotopyCategory
abbrev target (a : Vertex X) := left.ι ⋙ QHC.values a ⋙ toKanHomotopyCategory
/-- One natural isomorphism on the whole category of Reedy-left coefficients; no
functorial choice of a strict inverse in simplicial sets is assumed. -/
def comparison (a : Vertex X) (l m : Nat) : source a ≅ target a := by
  let e : source a ⟶ target a :=
    whiskerLeft left.ι (whiskerRight (QHC.frozenEvaluation a l m) toKanHomotopyCategory)
  have (P : left.FullSubcategory) : IsIso (e.app P) := by
    change IsIso (toKanHomotopyCategory.map (QGZ.denote P.obj.hom a (QGZ.original l m)))
    rw [QGZ.original_map]
    exact isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms (QGV.evaluation P.obj.hom P.property a))
  exact @asIso _ _ _ _ e ((NatTrans.isIso_iff_isIso_app e).2 fun P => inferInstance)
theorem component (a : Vertex X) (l m : Nat) (P : left.FullSubcategory) :
    (comparison a l m).hom.app P = toKanHomotopyCategory.map
      (QGZ.denote P.obj.hom a (QGZ.original l m)) := rfl
theorem inverse_square (a : Vertex X) (l m : Nat) {P Q : left.FullSubcategory}
    (k : P ⟶ Q) : (target a).map k ≫ (comparison a l m).inv.app Q =
      (comparison a l m).inv.app P ≫ (source a).map k :=
  (comparison a l m).inv.naturality k
#print axioms comparison
#print axioms component
#print axioms inverse_square
end
end QHD
