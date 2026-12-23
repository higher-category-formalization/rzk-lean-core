import NativeYonedaDiscreteEvaluation
import NativeYonedaRepresentables
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.Classical
open Pointed Representables
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [SmallCategory C] (b a : C)
abbrev X (C : Type u) [SmallCategory C] := Ordinary.base C
abbrev v (b : C) : Vertex (X C) := nerveEquiv.symm b
abbrev arrows := (SimplicialObject.const (Type u)).obj (b ⟶ a)
abbrev Y := orderedMappingSpace (X C) (v b) (v a)
abbrev o := ord (X C) (v b) (v a)
def edge (d : SimplexCategoryᵒᵖ) (y : (Y b a).obj d) : (nerve C).Edge (v b) (v a) where
  edge := (o b a).app d y
  src_eq := ConcreteCategory.congr_hom (NatTrans.congr_app (faces (X C) (v b) (v a)).1 d) y
  tgt_eq := ConcreteCategory.congr_hom (NatTrans.congr_app (faces (X C) (v b) (v a)).2 d) y
def toHom : Y b a ⟶ arrows b a where
  app d := ↾ fun y => nerve.homEquiv (edge b a d y)
  naturality d e θ := by
    apply ConcreteCategory.hom_ext; intro y
    apply congrArg (nerve.homEquiv (x:=v b) (y:=v a))
    apply SSet.Edge.ext
    exact (o b a).naturality_apply θ y
def raw : arrows b a ⟶ (X C).obj (op ⦋1⦌) :=
  (SimplicialObject.const (Type u)).map (↾ fun f : b ⟶ a =>
    ((nerve.homEquiv (x:=v b) (y:=v a)).symm f).edge)
def fromHom : arrows b a ⟶ Y b a :=
  pullback.lift (raw b a) (SSet.stdSimplex.isTerminalObj₀.from _) ((QIM.Geometry.match_iff _ (X C) _ _ _).2
    ⟨by apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
        exact ((nerve.homEquiv (x:=v b) (y:=v a)).symm f).src_eq,
     by apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
        exact ((nerve.homEquiv (x:=v b) (y:=v a)).symm f).tgt_eq⟩)
theorem from_fst : fromHom b a ≫ o b a = raw b a := pullback.lift_fst _ _ _
def orderedIso : Y b a ≅ arrows b a where
  hom := toHom b a
  inv := fromHom b a
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,from_fst,Category.id_comp]
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
      exact congrArg SSet.Edge.edge (nerve.homEquiv.symm_apply_apply (edge b a d y))
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  inv_hom_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro f
    change nerve.homEquiv (edge b a d ((fromHom b a).app d f)) = f
    apply nerve.homEquiv.symm.injective
    rw [Equiv.symm_apply_apply]; apply SSet.Edge.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (from_fst b a) d) f
/-- An isomorphism of the *actual simplicial mapping object* onto the
constant Hom set C(b,a), by the same source identity-evaluation map. -/
def yonedaIso : space (X C) (v b) (v a) ≅ arrows b a :=
  let : IsIso (universal (v a) (fatProjection (X C) (v b))) := FlatFamilies.ordinary_iso C (v a) (v b)
  asIso (universal (v a) (fatProjection (X C) (v b))) ≪≫ Representables.iso (X C) (v b) (v a) ≪≫ orderedIso b a
theorem on_staged {K : SSet.{u}} (F : direct (v a) (fatProjection (X C) (v b)) K) :
    toMapping (v a) _ _ F ≫ (yonedaIso b a).hom =
      result (v a) _ F ≫ (Representables.iso (X C) (v b) (v a)).hom ≫ toHom b a := by
  change toMapping _ _ _ F ≫ universal _ _ ≫ _ = _
  rw [← Category.assoc,exact_map,← evaluated]; rfl
end
end NativeYoneda.Staged.Classical
#print axioms NativeYoneda.Staged.Classical.yonedaIso
#print axioms NativeYoneda.Staged.Classical.on_staged
