import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
/-! Covariant Yoneda with a representable coefficient, with the *ordered*
mapping space as target. The orientation is Hom_X(b,a), not Hom_X(a,b).
This proof consumes the mathematical evaluation map, not a C1 reader. -/
open CategoryTheory Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QIM
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Geometry
abbrev row (X : BisimplicialSet.{u}) (n : Nat) := X.obj (op ⦋n⦌)
noncomputable abbrev rep (X : BisimplicialSet.{u}) (a : Vertex X) := covariantRepresentable X a
noncomputable abbrev π (X : BisimplicialSet.{u}) (a : Vertex X) := covariantRepresentableProjection X a

/-- Vertical naturality of the pinned, degreewise join chart. Horizontal
degree n is arbitrary; at n=0 this encodes the argument (z,f:a→z). -/
theorem chart_nat (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat)
    {d e : SimplexCategoryᵒᵖ} (r : d ⟶ e) (s : (row (rep X a) n).obj d) :
    ((covariantRepresentableObjEquiv X a n e) ((row (rep X a) n).map r s)).val =
    (row X (n+1)).map r ((covariantRepresentableObjEquiv X a n d s).val) := by
  let f := (pointedColumns X a).map r
  let z : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[n] ⟶ (pointedColumns X a).obj d := s
  change SSet.yonedaEquiv ((prefixPointJoinStdIso n).inv ≫ z.right ≫ f.right) =
    f.right.app (op ⦋n+1⦌) (SSet.yonedaEquiv ((prefixPointJoinStdIso n).inv ≫ z.right))
  rw [← Category.assoc,SSet.yonedaEquiv_comp]

noncomputable def forgetJoin (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    row (rep X a) n ⟶ row X (n+1) where
  app d := ↾fun s => (covariantRepresentableObjEquiv X a n d s).val
  naturality _ _ r := ConcreteCategory.hom_ext _ _ (chart_nat X a n r)

abbrev start (X : BisimplicialSet.{u}) (n : Nat) :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0).op
theorem forget_start (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) :
    forgetJoin X a n ≫ start X n = SSet.const a := by
  ext d s
  exact (covariantRepresentableObjEquiv X a n _ s).property
theorem forget_target (X : BisimplicialSet.{u}) (a : Vertex X) :
    forgetJoin X a 0 ≫ X.δ 0 = (π X a).app (op ⦋0⦌) := by
  ext d s
  exact (covariantRepresentableProjection_objEquiv X a 0 _ s).symm
theorem start_eq (X : BisimplicialSet.{u}) : start X 0 = X.δ (1 : Fin 2) := by
  change X.map _ = X.map _
  congr 2
  apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl

/-- Rebuild a point of the row from the original arrow and its source condition. -/
noncomputable def rebuild (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) (K : SSet.{u})
    (f : K ⟶ row X (n+1)) (h : f ≫ start X n = SSet.const a) : K ⟶ row (rep X a) n where
  app d := ↾fun k => (covariantRepresentableObjEquiv X a n d).symm
    ⟨f.app d k, congrArg (fun m : K ⟶ row X 0 => m.app d k) h⟩
  naturality d e r := by
    apply ConcreteCategory.hom_ext; intro k
    apply (covariantRepresentableObjEquiv X a n e).injective
    apply Subtype.ext
    change ((covariantRepresentableObjEquiv X a n e) ((covariantRepresentableObjEquiv X a n e).symm _)).val =
      ((covariantRepresentableObjEquiv X a n e) ((row (rep X a) n).map r
        ((covariantRepresentableObjEquiv X a n d).symm _))).val
    rw [Equiv.apply_symm_apply,chart_nat,Equiv.apply_symm_apply]
    exact f.naturality_apply r k

theorem rebuild_forget (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) (K : SSet.{u})
    (f : K ⟶ row X (n+1)) (h : f ≫ start X n = SSet.const a) :
    rebuild X a n K f h ≫ forgetJoin X a n = f := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro k
  let c := covariantRepresentableObjEquiv X a n d
  let e : {s : (row X (n+1)).obj d // (start X n).app d s = vertexInColumn X a d} := ⟨f.app d k,congrArg (fun m : K ⟶ row X 0 => m.app d k) h⟩
  exact congrArg Subtype.val (c.apply_symm_apply e)
theorem cancel_forget (X : BisimplicialSet.{u}) (a : Vertex X) (n : Nat) {K : SSet.{u}}
    {f g : K ⟶ row (rep X a) n} (h : f ≫ forgetJoin X a n = g ≫ forgetJoin X a n) : f = g := by
  ext d k
  apply (covariantRepresentableObjEquiv X a n _).injective
  apply Subtype.ext
  exact congrArg (fun m : K ⟶ row X (n+1) => m.app d k) h


abbrev one {U : SSet.{u}} := SSet.stdSimplex.isTerminalObj₀.from U
theorem match_iff (V : SSet.{u}) (X : BisimplicialSet.{u}) (x y : Vertex X) (g : V ⟶ row X 1) :
    g ≫ matchingMap X 1 = one ≫ orderedBoundaryPoint X x y ↔
      g ≫ X.δ 1 = SSet.const x ∧ g ≫ X.δ 0 = SSet.const y := by
  constructor
  · intro e
    constructor
    · apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro a
      exact ((matchingMap_eq_orderedBoundaryPoint_iff X x y d _ _).mp (ConcreteCategory.congr_hom (NatTrans.congr_app e d) a)).1
    · apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro a
      exact ((matchingMap_eq_orderedBoundaryPoint_iff X x y d _ _).mp (ConcreteCategory.congr_hom (NatTrans.congr_app e d) a)).2
  · rintro ⟨hs,ht⟩
    ext d a
    apply (matchingMap_eq_orderedBoundaryPoint_iff X x y d _ _).mpr
    exact ⟨ConcreteCategory.congr_hom (NatTrans.congr_app hs d) a,
      ConcreteCategory.congr_hom (NatTrans.congr_app ht d) a⟩


end Geometry
variable (X : BisimplicialSet.{u}) (b a : Vertex X)
abbrev F := pullback ((Geometry.π X b).app (op ⦋0⦌)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
abbrev O := orderedMappingSpace X b a
abbrev J := Geometry.forgetJoin X b 0
abbrev fp := pullback.fst ((Geometry.π X b).app (op ⦋0⦌)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
abbrev opj := pullback.fst (matchingMap X 1) (orderedBoundaryPoint X b a)
private theorem srcF : (fp X b a ≫ J X b) ≫ X.δ 1 = SSet.const b := by
  rw [Category.assoc,← Geometry.start_eq,Geometry.forget_start,SSet.comp_const]
private theorem tgtF : (fp X b a ≫ J X b) ≫ X.δ 0 = SSet.const a := by
  rw [Category.assoc,Geometry.forget_target,pullback.condition,SSet.comp_const]
def toOrdered : F X b a ⟶ O X b a :=
  pullback.lift (fp X b a ≫ J X b) (SSet.stdSimplex.isTerminalObj₀.from _)
    ((Geometry.match_iff _ X b a _).2 ⟨srcF X b a,tgtF X b a⟩)
theorem to_projection : toOrdered X b a ≫ opj X b a = fp X b a ≫ J X b := pullback.lift_fst _ _ _
private theorem ordFaces : (opj X b a ≫ X.δ 1 = SSet.const b ∧ opj X b a ≫ X.δ 0 = SSet.const a) := by
  apply (Geometry.match_iff _ X b a _).1
  rw [pullback.condition]
  congr 1
  apply SSet.stdSimplex.isTerminalObj₀.hom_ext
def under : O X b a ⟶ Geometry.row (Geometry.rep X b) 0 :=
  Geometry.rebuild X b 0 _ (opj X b a) (by rw [Geometry.start_eq]; exact (ordFaces X b a).1)
theorem under_forget : under X b a ≫ J X b = opj X b a := Geometry.rebuild_forget _ _ _ _ _ _
def fromOrdered : O X b a ⟶ F X b a :=
  pullback.lift (under X b a) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    rw [← Geometry.forget_target,← Category.assoc,under_forget,(ordFaces X b a).2,SSet.comp_const])
theorem from_projection : fromOrdered X b a ≫ fp X b a = under X b a := pullback.lift_fst _ _ _
def fiberIso : F X b a ≅ O X b a where
  hom := toOrdered X b a
  inv := fromOrdered X b a
  hom_inv_id := by
    apply pullback.hom_ext
    · apply Geometry.cancel_forget X b 0
      simp only [Category.assoc,Category.id_comp]
      rw [← Category.assoc (fromOrdered X b a) (fp X b a) _,from_projection,under_forget,to_projection]
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,to_projection,← Category.assoc,from_projection,under_forget,Category.id_comp]
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
def evaluation := covariantYonedaEvaluation (Geometry.π X b) a ≫ (fiberIso X b a).hom
#print axioms fiberIso
end
end QIM
