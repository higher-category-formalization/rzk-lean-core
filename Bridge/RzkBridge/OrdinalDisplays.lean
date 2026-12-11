module

public import RzkBridge.BisimplicialPullback
public import Mathlib.SetTheory.Ordinal.Basic

public section

/-!
# Ordinal presentations of Reedy display fibers

A small display can be put in ordinal coordinates by conjugating both
simplicial actions. The resulting projection is canonically compared to
the original by the chosen fiber equivalences.
-/

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

/-- The carrier of the initial ordinal of the actual projection fiber. -/
noncomputable abbrev OrdinalFiber {E B : BisimplicialSet.{u}} (p : E ⟶ B) {m n : Degree}
    (b : (B.obj m).obj n) : Type u := (Cardinal.mk (Fiber p b)).ord.ToType

/-- Choose coordinates in the initial ordinal and a bijection to the real fiber. -/
noncomputable def ordinalFiberEquiv {E B : BisimplicialSet.{u}} (p : E ⟶ B) {m n : Degree}
    (b : (B.obj m).obj n) : OrdinalFiber p b ≃ Fiber p b :=
  Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType (Cardinal.mk (Fiber p b))))

private def conjugateDiagram {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (obj : C → D) (iso : ∀ i, obj i ≅ F.obj i) : C ⥤ D where
  obj := obj
  map f := (iso _).hom ≫ F.map f ≫ (iso _).inv
  map_id i := by simp
  map_comp f g := by simp [Category.assoc]

private def conjugateDiagramIso {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (obj : C → D) (iso : ∀ i, obj i ≅ F.obj i) : conjugateDiagram F obj iso ≅ F :=
  NatIso.ofComponents iso (fun f => by simp [conjugateDiagram, Category.assoc])

private noncomputable def ordinalTotalEquiv {E B : BisimplicialSet.{u}} (p : E ⟶ B) (m n : Degree) :
    (Σ b : (B.obj m).obj n, OrdinalFiber p b) ≃ (E.obj m).obj n :=
  (Equiv.sigmaCongrRight (ordinalFiberEquiv p)).trans (Equiv.sigmaFiberEquiv ((p.app m).app n))

private noncomputable def ordinalColumn {E B : BisimplicialSet.{u}} (p : E ⟶ B) (m : Degree) : SSet.{u} :=
  conjugateDiagram (E.obj m) _ (fun n => (ordinalTotalEquiv p m n).toIso)

private noncomputable def ordinalColumnIso {E B : BisimplicialSet.{u}} (p : E ⟶ B) (m : Degree) :
    ordinalColumn p m ≅ E.obj m :=
  conjugateDiagramIso (E.obj m) _ (fun n => (ordinalTotalEquiv p m n).toIso)

/-- The actual total diagram in ordinal coordinates. Both simplicial
operators are conjugated by the chosen fiber bijections. -/
noncomputable def ordinalTotal {E B : BisimplicialSet.{u}} (p : E ⟶ B) : BisimplicialSet.{u} :=
  conjugateDiagram E (ordinalColumn p) (ordinalColumnIso p)

/-- Restore the original total bisimplicial diagram. -/
noncomputable def ordinalTotalIso {E B : BisimplicialSet.{u}} (p : E ⟶ B) : ordinalTotal p ≅ E :=
  conjugateDiagramIso E (ordinalColumn p) (ordinalColumnIso p)

noncomputable def ordinalProjection {E B : BisimplicialSet.{u}} (p : E ⟶ B) : ordinalTotal p ⟶ B :=
  (ordinalTotalIso p).hom ≫ p

/-- A bisimplex of the ordinal presentation consists of the base and
its chosen ordinal coordinate. -/
noncomputable def ordinalTotalPoint {E B : BisimplicialSet.{u}} (p : E ⟶ B)
    (m n : Degree) (b : (B.obj m).obj n) (a : OrdinalFiber p b) : ((ordinalTotal p).obj m).obj n :=
  ⟨b, a⟩

/-- The restored diagram uses the chosen fiber equivalence at each point. -/
theorem ordinalTotalIso_apply {E B : BisimplicialSet.{u}} (p : E ⟶ B)
    (m n : Degree) (b : (B.obj m).obj n) (a : OrdinalFiber p b) :
    (((ordinalTotalIso p).hom.app m).app n) (ordinalTotalPoint p m n b a) =
      (ordinalFiberEquiv p b a).val := by
  change (ordinalFiberEquiv p b a).val = _
  exact (Eq.refl ((ordinalFiberEquiv p b a).val)).symm

/-- The initial ordinal of a fiber is unchanged by actual base change. -/
theorem ordinalFiber_pullback {P E X B : BisimplicialSet.{u}}
    {a : P ⟶ E} {p : P ⟶ X} {f : E ⟶ B} {σ : X ⟶ B} (h : IsPullback a p f σ)
    {m n : Degree} (x : (X.obj m).obj n) :
    OrdinalFiber p x = OrdinalFiber f ((σ.app m).app n x) :=
  congrArg (fun c : Cardinal => c.ord.ToType) (Cardinal.mk_congr (fiberEquiv h x))

/-- The projection forgets only the chosen ordinal coordinate. -/
theorem ordinalProjection_apply {E B : BisimplicialSet.{u}} (p : E ⟶ B)
    (m n : Degree) (b : (B.obj m).obj n) (a : OrdinalFiber p b) :
    ((ordinalProjection p).app m).app n (ordinalTotalPoint p m n b a) = b :=
  (ordinalFiberEquiv p b a).property

/-- An ordinal presentation of any given small relative Reedy display.
The comparison is a geometric isomorphism over the same base, and the
actual fiber bound is transported along it. -/
noncomputable def SmallReedyDisplay.ordinalPresentation {B : BisimplicialSet.{u}} {κ : Cardinal.{u}}
    (A : SmallReedyDisplay B κ) : CartesianDisplay A (𝟙 B) :=
  A.baseChange (IsPullback.of_horiz_isIso
    (fst := (ordinalTotalIso A.proj).hom) (snd := ordinalProjection A.proj)
    (f := A.proj) (g := 𝟙 B) ⟨(Category.comp_id _).symm⟩)

end RzkBridge
