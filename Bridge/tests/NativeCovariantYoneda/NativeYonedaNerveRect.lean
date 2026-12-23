import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial
namespace NativeYoneda.NerveRigidity
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev Rect (n : ℕ) := ULift.{u} (Fin (n+1) × Fin 2)
def level (n : ℕ) (t : Fin 2) : Fin (n+1) ⥤ Rect.{u} n :=
  (show Monotone (fun i : Fin (n+1) => (⟨(i,t)⟩ : Rect.{u} n)) from
    fun _ _ h => ⟨h, le_rfl⟩).functor
def line {n : ℕ} (i : Fin (n+1)) : Fin 2 ⥤ Rect.{u} n :=
  (show Monotone (fun t : Fin 2 => (⟨(i,t)⟩ : Rect.{u} n)) from
    fun _ _ h => ⟨le_rfl,h⟩).functor
def vertical {n : ℕ} (i : Fin (n+1)) : (level.{u} n 0).obj i ⟶ (level n 1).obj i :=
  homOfLE (show (⟨(i,(0:Fin 2))⟩ : Rect.{u} n) ≤ ⟨(i,(1:Fin 2))⟩ from ⟨le_rfl,show (0:Fin 2) ≤ 1 by decide⟩)
private theorem constant_arrow {C : Type u} [SmallCategory C] (L : Fin 2 ⥤ C)
    (c : C) (hL : L = (Functor.const _).obj c) :
    ∃ h : L.obj 0 = L.obj 1, L.map (homOfLE (show (0:Fin 2) ≤ 1 by decide)) = eqToHom h := by
  subst L; exact ⟨rfl,rfl⟩
/-- In an ordinary category, a rectangle whose vertical components are
identities has literally the same horizontal functor at both ends. -/
theorem levels_equal {C : Type u} [SmallCategory C] {n : ℕ} (F : Rect.{u} n ⥤ C)
    (hv : ∀ i, ∃ c, line i ⋙ F = (Functor.const _).obj c) :
    level n 0 ⋙ F = level n 1 ⋙ F := by
  have h (i : Fin (n+1)) : ∃ h : F.obj ((level n 0).obj i) = F.obj ((level n 1).obj i),
      F.map (vertical i) = eqToHom h := by
    obtain ⟨c,hc⟩ := hv i
    exact constant_arrow (line i ⋙ F) c hc
  choose o e using h
  apply ComposableArrows.ext o
  intro i hi
  let j : Fin (n+1) := ⟨i,by omega⟩
  let k : Fin (n+1) := ⟨i+1,by omega⟩
  let x : j ⟶ k := homOfLE (show j ≤ k by change i ≤ i+1; omega)
  have q : (level n 0).map x ≫ vertical k = vertical j ≫ (level n 1).map x := Subsingleton.elim _ _
  have t := congrArg F.map q
  rw [Functor.map_comp,Functor.map_comp,e,e] at t
  change F.map ((level n 0).map x) = eqToHom (o j) ≫ F.map ((level n 1).map x) ≫ eqToHom (o k).symm
  rw [← Category.assoc, ← t, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
end
end NativeYoneda.NerveRigidity
#print axioms NativeYoneda.NerveRigidity.levels_equal
