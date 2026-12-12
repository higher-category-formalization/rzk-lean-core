module

public import RzkBridge.ReedyLocality
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Restriction to bisimplices

A presheaf on bisimplicial sets gives a bisimplicial set of codes by evaluation
on representables. Its sections yield classifying maps, natural in the base.
Equality of these maps detects precisely agreement on representable tests.
-/

@[expose] public section

open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped CategoryTheory.Prod Simplicial

namespace RzkBridge

universe u

variable {B X : BisimplicialSet.{u}} {i i' i'' j j' j'' : Degree}

theorem bisimplexMap_natural (f : X ⟶ B) (x : (X.obj i).obj j) :
    bisimplexMap ((f.app i).app j x) = bisimplexMap x ≫ f := by
  apply (bisimplexEquiv _ _ B).injective
  rw [bisimplexEquiv_apply, bisimplexMap_id, bisimplexEquiv_apply,
    NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, bisimplexMap_id]

theorem bisimplexMap_bisimplexId (m n : ℕ) :
    bisimplexMap (bisimplexId.{u} m n) = 𝟙 _ := by
  apply (bisimplexEquiv _ _ _).injective
  rw [bisimplexEquiv_apply, bisimplexMap_id, bisimplexEquiv_apply]
  rfl

/-- The map of bisimplices inducing simultaneous restriction in both variables. -/
def bisimplexArrow (α : i ⟶ i') (β : j ⟶ j') :
    bisimplex.{u} i'.unop.len j'.unop.len ⟶ bisimplex i.unop.len j.unop.len :=
  bisimplexMap (mapCell _ α β (bisimplexId i.unop.len j.unop.len))

theorem bisimplexMap_mapCell (α : i ⟶ i') (β : j ⟶ j') (x : (B.obj i).obj j) :
    bisimplexMap (mapCell B α β x) = bisimplexArrow α β ≫ bisimplexMap x := by
  unfold bisimplexArrow
  rw [← bisimplexMap_natural, mapCell_natural, bisimplexMap_id]

theorem bisimplexArrow_id (i j : Degree) :
    bisimplexArrow.{u} (𝟙 i) (𝟙 j) = 𝟙 _ := by
  exact bisimplexMap_bisimplexId _ _

theorem bisimplexArrow_comp (α : i ⟶ i') (β : j ⟶ j') (γ : i' ⟶ i'') (δ : j' ⟶ j'') :
    bisimplexArrow.{u} (α ≫ γ) (β ≫ δ) = bisimplexArrow γ δ ≫ bisimplexArrow α β := by
  refine Eq.trans ?_ (bisimplexMap_mapCell γ δ (mapCell _ α β (bisimplexId i.unop.len j.unop.len)))
  unfold bisimplexArrow
  exact congrArg bisimplexMap (ConcreteCategory.congr_hom
    ((Functor.uncurry.obj (bisimplex i.unop.len j.unop.len)).map_comp (α ×ₘ β) (γ ×ₘ δ)) _)

/-- The indexing functor for restricting a presheaf to bisimplices. -/
def bisimplexIndex : Degree × Degree ⥤ BisimplicialSet.{u}ᵒᵖ where
  obj d := op (bisimplex d.1.unop.len d.2.unop.len)
  map f := (bisimplexArrow f.1 f.2).op
  map_id _ := congrArg Quiver.Hom.op (bisimplexArrow_id _ _)
  map_comp f g := congrArg Quiver.Hom.op (bisimplexArrow_comp f.1 f.2 g.1 g.2)

variable (P : BisimplicialSet.{u}ᵒᵖ ⥤ Type u)

/-- Evaluate the presheaf on all representable bisimplices. -/
abbrev bisimplexRestriction : BisimplicialSet.{u} :=
  Functor.curry.obj (bisimplexIndex ⋙ P)

theorem bisimplexRestriction_mapCell (α : i ⟶ i') (β : j ⟶ j')
    (t : ((bisimplexRestriction P).obj i).obj j) :
    mapCell (bisimplexRestriction P) α β t = P.map (bisimplexArrow α β).op t := by
  apply ConcreteCategory.congr_hom (f := P.map (bisimplexArrow α (𝟙 j)).op ≫
    P.map (bisimplexArrow (𝟙 i') β).op) (g := P.map (bisimplexArrow α β).op)
  rw [← P.map_comp, ← op_comp, ← bisimplexArrow_comp,
    Category.comp_id, Category.id_comp]

private theorem mapCell_id_left (β : j ⟶ j') (x : (B.obj i).obj j) :
    mapCell B (𝟙 i) β x = (B.obj i).map β x := by
  rw [mapCell, B.map_id, NatTrans.id_app, types_id_apply]

private theorem mapCell_id_right (α : i ⟶ i') (x : (B.obj i).obj j) :
    mapCell B α (𝟙 j) x = (B.map α).app j x := by
  rw [mapCell, (B.obj i').map_id, types_id_apply]

/-- A section determines a map by restriction along each cell of the base. -/
def classify (t : P.obj (op B)) : B ⟶ bisimplexRestriction P where
  app i :=
    { app := fun _ => ↾fun x => P.map (bisimplexMap x).op t
      naturality := by
        intro j j' β
        ext x
        change P.map (bisimplexMap ((B.obj i).map β x)).op t =
          P.map (bisimplexArrow (𝟙 i) β).op (P.map (bisimplexMap x).op t)
        have h := bisimplexMap_mapCell (𝟙 i) β x
        rw [mapCell_id_left] at h
        rw [h, op_comp, P.map_comp, types_comp_apply] }
  naturality := by
    intro i i' α
    ext j x
    change P.map (bisimplexMap ((B.map α).app j x)).op t =
      P.map (bisimplexArrow α (𝟙 j)).op (P.map (bisimplexMap x).op t)
    have h := bisimplexMap_mapCell α (𝟙 j) x
    rw [mapCell_id_right] at h
    rw [h, op_comp, P.map_comp, types_comp_apply]

theorem classify_apply (t : P.obj (op B)) (x : (B.obj i).obj j) :
    ((classify P t).app i).app j x = P.map (bisimplexMap x).op t := rfl

theorem classify_natural (f : X ⟶ B) (t : P.obj (op B)) :
    classify P (P.map f.op t) = f ≫ classify P t := by
  ext i j x
  change P.map (bisimplexMap x).op (P.map f.op t) =
    P.map (bisimplexMap ((f.app i).app j x)).op t
  rw [bisimplexMap_natural, op_comp, P.map_comp, types_comp_apply]

theorem classify_bisimplexId {m n : ℕ} (t : P.obj (op (bisimplex m n))) :
    ((classify P t).app (op ⦋m⦌)).app (op ⦋n⦌) (bisimplexId m n) = t := by
  rw [classify_apply, bisimplexMap_bisimplexId, op_id, P.map_id, types_id_apply]

/-- The classifying map on a representable is exactly its Yoneda transpose. -/
theorem classify_bisimplex {m n : ℕ} (t : P.obj (op (bisimplex m n))) :
    classify P t = bisimplexMap (B := bisimplexRestriction P) (m := m) (n := n) t := by
  apply (bisimplexEquiv m n _).injective
  rw [bisimplexEquiv_apply, classify_bisimplexId]
  exact ((bisimplexEquiv m n (bisimplexRestriction P)).apply_symm_apply t).symm

/-- Two global sections have the same classifying map precisely when they
agree after restriction along all representable probes. -/
theorem classify_eq_iff (t s : P.obj (op B)) :
    classify P t = classify P s ↔ ∀ m n : ℕ, ∀ b : bisimplex m n ⟶ B,
      P.map b.op t = P.map b.op s := by
  constructor
  · intro h m n b
    have h' : classify P (P.map b.op t) = classify P (P.map b.op s) := by
      rw [classify_natural, classify_natural, h]
    rw [← classify_bisimplexId P (P.map b.op t), h', classify_bisimplexId]
  · intro h
    ext i j x
    exact h _ _ (bisimplexMap x)

end RzkBridge
