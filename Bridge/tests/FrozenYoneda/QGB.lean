import QFZ
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidStandardSimplex
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QGB
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev W (n : ℕ) := Codiscrete (ULift.{0} (Fin (n+1)))
def embed (n : ℕ) : Fin (n+1) ⥤ W n := Codiscrete.functor (fun k => ULift.up k)
variable {C : Type} [Groupoid.{0} C]
def pref {n : ℕ} (F : Fin (n+1) ⥤ C) (t : Fin (n+1)) : F.obj 0 ⟶ F.obj t :=
  F.map (homOfLE (Fin.zero_le t))
/-- An arrow in the indiscrete ordinal is forced by the two arrows out of
the zeroth vertex. Functoriality is cancellation in the target groupoid. -/
def extend {n : ℕ} (F : Fin (n+1) ⥤ C) : W n ⥤ C where
  obj x := F.obj x.as.down
  map {x y} _ := inv (pref F x.as.down) ≫ pref F y.as.down
  map_id _ := by simp
  map_comp _ _ := by simp
theorem extend_restrict {n : ℕ} (F : Fin (n+1) ⥤ C) : embed n ⋙ extend F = F := by
  refine CategoryTheory.Functor.ext (F := embed n ⋙ extend F) (G := F) (fun _ => rfl) ?_
  intro x y h
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change inv (pref F x) ≫ pref F y = F.map h
  apply (cancel_epi (pref F x)).mp
  rw [IsIso.hom_inv_id_assoc]; change F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp]
  rfl
theorem restrict_extend {n : ℕ} (H : W n ⥤ C) : extend (embed n ⋙ H) = H := by
  refine CategoryTheory.Functor.ext (F := extend (embed n ⋙ H)) (G := H) (fun _ => rfl) ?_
  intro x y h
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change inv (H.map ((embed n).map (homOfLE (Fin.zero_le x.as.down)))) ≫ _ = _
  apply (cancel_epi (H.map ((embed n).map (homOfLE (Fin.zero_le x.as.down))))).mp
  rw [IsIso.hom_inv_id_assoc]
  change H.map _ = H.map _ ≫ H.map _
  rw [← H.map_comp]
  rfl
/-- Restrict a groupoid-weight test to its ordered simplex on the same vertices. -/
def restriction (C : Type) [Category.{0} C] : ordinalGroupoidSingular.obj (nerve C) ⟶ nerve C where
  app d := ↾ fun f => SSet.yonedaEquiv ((simplexToOrdinalGroupoid.app d.unop) ≫ f)
  naturality {d e} α := by
    apply ConcreteCategory.hom_ext; intro f
    let g : ordinalGroupoidNerve.obj d.unop ⟶ nerve C := f
    change SSet.yonedaEquiv (simplexToOrdinalGroupoid.app e.unop ≫ ordinalGroupoidNerve.map α.unop ≫ g) =
      (nerve C).map α.unop.op (SSet.yonedaEquiv (simplexToOrdinalGroupoid.app d.unop ≫ g))
    rw [SSet.yonedaEquiv_naturality,← Category.assoc,← simplexToOrdinalGroupoid.naturality α.unop,Category.assoc]
theorem restriction_map {n : SimplexCategory} (H : W n.len ⥤ C) :
    (restriction C).app (op n) (nerveMap H) = embed n.len ⋙ H := rfl
theorem comparison_iso (C : Type) [Groupoid.{0} C] : IsIso (restriction C) := by
  apply (NatTrans.isIso_iff_isIso_app _).2; intro d; apply (isIso_iff_bijective _).2
  let n := d.unop.len
  constructor
  · intro f g h
    let F : W n ⥤ C := (nerveFunctor.{0,0}.preimage (X := Cat.of (W n)) (Y := Cat.of C) f).toFunctor
    let G : W n ⥤ C := (nerveFunctor.{0,0}.preimage (X := Cat.of (W n)) (Y := Cat.of C) g).toFunctor
    have ef : nerveMap F = f := nerveFunctor.map_preimage (X := Cat.of (W n)) (Y := Cat.of C) f
    have eg : nerveMap G = g := nerveFunctor.map_preimage (X := Cat.of (W n)) (Y := Cat.of C) g
    have e : embed n ⋙ F = embed n ⋙ G := by
      change (restriction C).app d (nerveMap F) = (restriction C).app d (nerveMap G)
      simpa only [ef,eg] using h
    have z : F = G := (restrict_extend F).symm.trans ((congrArg (extend (C := C)) e).trans (restrict_extend G))
    exact ef.symm.trans ((congrArg nerveMap z).trans eg)
  · intro s
    exact ⟨nerveMap (extend s),extend_restrict s⟩
#print axioms extend_restrict
#print axioms restrict_extend
#print axioms comparison_iso
end
end QGB
