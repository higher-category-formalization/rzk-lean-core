import NativeYonedaClassicalHom
import Mathlib.CategoryTheory.SingleObj
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.Classical
open Pointed Representables
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [SmallCategory C]
def family {b a : C} (f : b ⟶ a) : direct (v a) (fatProjection (X C) (v b)) pt :=
  (toMapping (v a) _ pt).symm ((SSet.const (Y:=arrows b a) f) ≫ (yonedaIso b a).inv)
theorem read_family {b a : C} (f : b ⟶ a) :
    toMapping (v a) _ pt (family f) ≫ (yonedaIso b a).hom = SSet.const (Y:=arrows b a) f := by
  rw [family,Equiv.apply_symm_apply,Category.assoc,Iso.inv_hom_id,Category.comp_id]
theorem family_injective (b a : C) : Function.Injective (@family C _ b a) := by
  intro f g e
  have h := (read_family f).symm.trans ((congrArg (fun F => toMapping (v a) _ pt F ≫ (yonedaIso b a).hom) e).trans (read_family g))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm (0:Fin 1))

/-- The identity here is the actual identity natural family, not an arbitrary
inverse choice for the identity arrow of C. -/
theorem identity_value (a : C) :
    identityFamily (X C) (v a) ≫ (yonedaIso a a).hom = SSet.const (Y:=arrows a a) (𝟙 a) := by
  change identityFamily (X C) (v a) ≫ universal _ _ ≫ _ ≫ _ = _
  rw [exact_map]
  change identityFamily (X C) (v a) ≫ fatEvaluation _ _ ≫ toOrdered _ _ _ ≫ toHom a a = _
  rw [← Category.assoc (fatEvaluation _ _) (toOrdered _ _ _),← Category.assoc]
  change (identityFamily (X C) (v a) ≫ evaluation (X C) (v a) (v a)) ≫ toHom a a = _
  let A := identityFamily (X C) (v a) ≫ evaluation (X C) (v a) (v a)
  have h := evaluate_identity (X C) (v a)
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
  change nerve.homEquiv (edge a a d (A.app d z)) = 𝟙 a
  refine Eq.trans ?_ (nerve.homEquiv_id (C:=C) (v a))
  apply congrArg (nerve.homEquiv (x:=v a) (y:=v a)); apply SSet.Edge.ext
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app h d) z
  exact q

/-- One object need not mean one representable endomorphism. The two
noncommuting permutation words give different literal staged families. -/
theorem permutations_separate :
    let G := Equiv.Perm (Fin 3)
    let a := SingleObj.star G
    let s : a ⟶ a := Equiv.swap (0:Fin 3) 1
    let t : a ⟶ a := Equiv.swap (1:Fin 3) 2
    family (s ≫ t) ≠ family (t ≫ s) := by
  dsimp only
  intro h
  have e := family_injective _ _ h
  have z := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) e
  exact (by decide : (Equiv.swap (1:Fin 3) 2) ((Equiv.swap (0:Fin 3) 1) 0) ≠
    (Equiv.swap (0:Fin 3) 1) ((Equiv.swap (1:Fin 3) 2) 0)) z
end
end NativeYoneda.Staged.Classical
#print axioms NativeYoneda.Staged.Classical.identity_value
#print axioms NativeYoneda.Staged.Classical.permutations_separate
