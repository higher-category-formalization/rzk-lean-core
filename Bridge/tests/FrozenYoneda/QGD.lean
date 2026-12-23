import QGC
import QFY
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGD
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev X := QFT.X 1
abbrev a := QFT.root 1
abbrev E := X ⊗ QGC.E
abbrev p : E ⟶ X := fst X QGC.E
abbrev F := QFN.Fiber p a
theorem left : IsReedyLeftFibration p := by
  let h := IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct X QGC.E) vertexObjectIsTerminal
  exact QFJ.baseChange h.flip QGC.left
def proj : F ⟶ QGC.E.obj (op ⦋0⦌) := pullback.fst _ _ ≫ (snd X QGC.E).app _
def rawFiberIso : F ≅ QGC.E.obj (op ⦋0⦌) := by
  have : IsIso proj := by
    apply isIso_of_yoneda_map_bijective; intro K
    exact (QFK.fiberEquiv X a K (QGC.E.obj (op ⦋0⦌))).bijective
  exact asIso proj
def fiberIso : F ≅ QFZ.BG := rawFiberIso ≪≫ QGC.rowIso
theorem nontrivial_loop : ∃ t : SSet.hoFunctor.obj F, ∃ f : t ⟶ t, IsIso f ∧ f ≠ 𝟙 t := by
  let e := SSet.hoFunctor.mapIso (QGC.fiberIso ≪≫ fiberIso.symm)
  let Y := (Cat.equivOfIso e).functor
  obtain ⟨t,f,hi,ne⟩ := QGC.nontrivial_loop
  refine ⟨Y.obj t,Y.map f,Functor.map_isIso _ _,?_⟩
  intro h
  exact ne (Y.map_injective (h.trans (Y.map_id t).symm))
theorem weak_eval (l m : ℕ) : IsIso (toKanHomotopyCategory.map (QFG.realize p a _ (𝟙 _) (QFG.bodySpine l m))) :=
  QFY.rooted_weak p left l m
#print axioms left
#print axioms fiberIso
#print axioms nontrivial_loop
#print axioms weak_eval
end
end QGD
