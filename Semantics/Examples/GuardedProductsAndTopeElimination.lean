import Semantics.Examples.HorizontalInterval
import Semantics.ShapeProducts
import Semantics.TopeElimination

/-!
# A moving guard and a two-face cover

The standard horizontal interval has two distinct endpoints. The two order
faces cover its square and meet on the diagonal. Gluing their projections
computes to the smaller coordinate and specializes to zero on the zero edge.
-/

namespace Semantics.Examples

open RzkCore ShapeContexts RestrictionModel

private abbrev D := horizontalInterval
private abbrev Shape := D.diagram

private def product (X Y : BisimplicialSet) : BisimplicialSet where
  obj p q := X.obj p q × Y.obj p q
  map f g z := (X.map f g z.1, Y.map f g z.2)

private theorem product_laws {X Y : BisimplicialSet} (hx : X.IsDiagram) (hy : Y.IsDiagram) :
    (product X Y).IsDiagram where
  map_id z := Prod.ext (hx.map_id z.1) (hy.map_id z.2)
  map_comp f g f' g' z := Prod.ext (hx.map_comp f g f' g' z.1) (hy.map_comp f g f' g' z.2)

private abbrev Square := product Shape Shape

private def lower : Subobject Square where
  holds z := D.le z.1 z.2
  map_mem f g _ h := D.map_le f g h

private def upper : Subobject Square where
  holds z := D.le z.2 z.1
  map_mem f g _ h := D.map_le f g h

private theorem squareCover : Covers lower upper := fun _ _ z => D.total z.1 z.2

private def fiberDisplay {X Y : BisimplicialSet} (hx : X.IsDiagram) (hy : Y.IsDiagram) : Display X where
  total := product X Y
  laws := product_laws hx hy
  proj.app _ _ z := z.1
  proj.naturality _ _ _ := rfl

private def graph {X Y Z : BisimplicialSet} (hx : X.IsDiagram) (hy : Y.IsDiagram)
    (base : BisimplicialHom Z X) (value : BisimplicialHom Z Y) :
    DisplaySection (fiberDisplay hx hy) base where
  lift.app p q z := (base.app p q z, value.app p q z)
  lift.naturality f g z := Prod.ext (base.naturality f g z) (value.naturality f g z)
  over _ _ _ := rfl

private def leftBranch :=
  graph (product_laws D.laws D.laws) D.laws lower.inclusion
    {app := fun _ _ z => z.1.1, naturality := fun _ _ _ => rfl}

private def rightBranch :=
  graph (product_laws D.laws D.laws) D.laws upper.inclusion
    {app := fun _ _ z => z.1.2, naturality := fun _ _ _ => rfl}

private abbrev squareDisplay : Display Square := fiberDisplay (product_laws D.laws D.laws) D.laws

private theorem branchAgreement : AgreeOnIntersection (σ := BisimplicialHom.id Square)
    (S := lower) (T := upper) leftBranch rightBranch :=
  fun _ _ _ hl hr => Prod.ext rfl (D.antisymm hl hr)

private noncomputable def glued :=
  glueSections (σ := BisimplicialHom.id Square) leftBranch rightBranch squareCover branchAgreement

private def zeroEdge : BisimplicialHom Shape Square where
  app p q a := (D.zero p q, a)
  naturality f g _ := Prod.ext (D.map_zero f g).symm rfl

/-- All degrees of the overlap contain the zero diagonal. -/
theorem orderFaces_overlap (p q : Nat) : ∃ z : Square.obj p q, lower.holds z ∧ upper.holds z :=
  ⟨(D.zero p q, D.zero p q), D.refl _, D.refl _⟩

theorem orderFaces_value_lower {p q} (z : Square.obj p q) (h : lower.holds z) :
    (glued.lift.app p q z).2 = z.1 :=
  congrArg (fun b : DisplaySection squareDisplay lower.inclusion => (b.lift.app p q ⟨z, h⟩).2)
    (glueSections_left (σ := BisimplicialHom.id Square) leftBranch rightBranch squareCover branchAgreement)

theorem orderFaces_value_upper {p q} (z : Square.obj p q) (h : upper.holds z) :
    (glued.lift.app p q z).2 = z.2 :=
  congrArg (fun b : DisplaySection squareDisplay upper.inclusion => (b.lift.app p q ⟨z, h⟩).2)
    (glueSections_right (σ := BisimplicialHom.id Square) leftBranch rightBranch squareCover branchAgreement)

/-- The glue on the endpoint edge is the constant zero section. -/
theorem orderFaces_zero_edge (p q : Nat) (a : Shape.obj p q) :
    ((glued.precompose zeroEdge).lift.app p q a).2 = D.zero p q :=
  orderFaces_value_lower (zeroEdge.app p q a) (D.zero_le a)

private def constantColor (e : Bool) : BisimplicialHom Square
    {obj := fun _ _ => Bool, map := fun _ _ b => b} where
  app _ _ _ := e
  naturality _ _ _ := rfl

private def leftColor := graph (product_laws D.laws D.laws) ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  lower.inclusion ((constantColor false).comp lower.inclusion)

private def rightColor := graph (product_laws D.laws D.laws) ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  upper.inclusion ((constantColor true).comp upper.inclusion)

/-- Each constant color is a section on its own face. They disagree at (0,0). -/
theorem orderFaces_reject_conflicting_colors :
    ¬ ∃ b : DisplaySection _ (BisimplicialHom.id Square),
      b.precompose lower.inclusion = leftColor ∧ b.precompose upper.inclusion = rightColor := by
  rintro ⟨b, hleft, hright⟩
  have hn := agreeOnIntersection_of_extension (S := lower) (T := upper) (b := b) hleft hright
  have hd := hn 0 0 (D.zero 0 0, D.zero 0 0) (D.refl _) (D.refl _)
  cases congrArg Prod.snd hd

private abbrev Ξ : CubeCtx := [.interval]
private abbrev guard : Tope := .le (.var 0) (.var 1)
private abbrev J := guardedCube D Ξ .interval guard
private abbrev Base := cubeDiagram D Ξ

private def allOuter : BisimplicialHom Base (topeContext D (Ξ := Ξ) []).domain where
  app _ _ x := ⟨x, by simp [topeContext, satisfies]⟩
  naturality _ _ _ := rfl

private theorem sortedOuter : CubeTyping Ξ (.var 0) .interval := .var rfl

private theorem allowedOuter : TopeEntails Ξ [] (guard.subst (CubeSubst.single sortedOuter)) :=
  .leRefl

private theorem guardScope : guard.checkScope (.interval :: Ξ) = true := rfl

private def argument := guardedTerm D guardScope sortedOuter allowedOuter allOuter

private def family : Display J.total := fiberDisplay J.laws D.laws

private def body : DisplaySection family
    (ShapeProduct.argumentBase (J := J) (σ := BisimplicialHom.id Base) (cubeDiagram_laws D Ξ)) :=
  graph J.laws D.laws _ {app := fun p q _ => D.one p q, naturality := fun f g _ => (D.map_one f g).symm}

/-- Applying the guarded abstraction to the outer variable computes in its
actual guarded fiber. The guard is t ≤ x and the chosen argument is t = x. -/
theorem movingGuard_beta (p q : Nat) (x : Base.obj p q) :
    ((ShapeProduct.applyAt (cubeDiagram_laws D Ξ) (cubeDiagram_laws D Ξ)
      (ShapeProduct.intro (cubeDiagram_laws D Ξ) (cubeDiagram_laws D Ξ) body)
      argument (guardedTerm_over D guardScope sortedOuter allowedOuter allOuter)).lift.app p q x).2 =
      D.one p q :=
  congrArg (fun b : DisplaySection family argument => (b.lift.app p q x).2)
    (ShapeProduct.applyAt_intro (cubeDiagram_laws D Ξ) (cubeDiagram_laws D Ξ) body argument
      (guardedTerm_over D guardScope sortedOuter allowedOuter allOuter))

private def oppositeEndpoints : CubeSubst [] (.interval :: Ξ) :=
  CubeSubst.cons .one (CubeSubst.cons .zero (CubeSubst.empty []))

/-- The same moving guard excludes t = 1 at x = 0. -/
theorem movingGuard_rejects_opposite_endpoints
    (x : Points (D.diagram.obj 0 0) []) :
    ¬ (topeSubobject D (Ξ := .interval :: Ξ) guard).holds (reindex D oppositeEndpoints x) := by
  intro h
  have h' := (holds_le_iff D (r := .var 0) (s := .var 1)
    (a := D.one 0 0) (b := D.zero 0 0) rfl rfl).mp h
  exact D.zero_ne_one 0 0 (D.antisymm (D.zero_le _) h')

end Semantics.Examples
