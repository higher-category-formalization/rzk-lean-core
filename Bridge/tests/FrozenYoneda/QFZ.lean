import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import QFW
import QFX
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import Mathlib.CategoryTheory.SingleObj
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.Logic.Equiv.Basic
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFZ
noncomputable section
abbrev G := Equiv.Perm Bool
abbrev C := SingleObj G
abbrev BG : SSet.{0} := nerve C
abbrev X := QFT.X 1
def b : Vertex X := QFW.last 1
abbrev p := QFK.projection X BG
abbrev F := QFN.Fiber p b
def label : F ⟶ BG := pullback.fst _ _ ≫ (QFK.label X BG).app (op ⦋0⦌)
instance : IsIso label := by
  apply isIso_of_yoneda_map_bijective
  intro T
  exact (QFK.fiberEquiv X b T BG).bijective
def catIso : SSet.hoFunctor.obj F ≅ Cat.of C :=
  SSet.hoFunctor.mapIso (asIso label) ≪≫ CategoryTheory.nerveFunctorCompHoFunctorIso.app (Cat.of C)
theorem BGkan : BG.KanComplex := by
  let i := CategoryTheory.nerveFunctorCompHoFunctorIso.app (Cat.of C)
  let e := Cat.equivOfIso i
  let hr : e.functor.ReflectsIsomorphisms := e.fullyFaithfulFunctor.reflectsIsomorphisms
  let hg : IsGroupoid (Cat.of C) := inferInstanceAs (IsGroupoid (SingleObj G))
  exact (kanComplex_iff_quasicategory_and_isGroupoid BG).2
    ⟨inferInstance,@isGroupoid_of_reflects_iso _ _ _ _ e.functor hr hg⟩
theorem kan : F.KanComplex := by
  have := BGkan
  have : Fibration label := (fibration_iff _).2 ((fibrations SSet.{0}).of_isIso _)
  exact isFibrant_of_fibration label
/-- A nonidentity automorphism of an object of the homotopy category of
the actual strict evaluation fiber (which is Kan). This witnesses π₁,
not merely an inequality between two raw edges. -/
theorem nontrivial_loop : ∃ t : SSet.hoFunctor.obj F, ∃ f : t ⟶ t, IsIso f ∧ f ≠ 𝟙 t := by
  let t := SingleObj.star G
  let swap : t ⟶ t := Equiv.swap false true
  have ne : swap ≠ 𝟙 t := by
    intro h
    have e := congrArg (fun (p : Equiv.Perm Bool) => p false) h
    change Equiv.swap false true false = false at e
    simp at e
  let Y := (Cat.equivOfIso catIso.symm).functor
  have : IsIso swap := by
    refine ⟨⟨swap,?_,?_⟩⟩ <;> change Equiv.swap false true * Equiv.swap false true = (1 : Equiv.Perm Bool) <;> ext x <;> cases x <;> rfl
  refine ⟨Y.obj t,Y.map swap,?_,?_⟩
  · exact Functor.map_isIso _ _
  · intro h
    exact ne (Y.map_injective (h.trans (Y.map_id t).symm))
theorem actual_iso (l m : ℕ) : IsIso (QFG.realize p b _ (𝟙 _) (QFG.bodySpine l m)) := by
  rw [QFG.map_eq]
  exact QFW.last_eval 1 p
#print axioms kan
#print axioms nontrivial_loop
#print axioms actual_iso
end
end QFZ
