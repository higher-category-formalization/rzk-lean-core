import RzkBridge.C1MarkedTest
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Indexed restriction of the free marks
Phase III, split-guards §4 (reading edition d63a8dfb, specification
8c97f8ab716bc372). An ordinary index, or its opposite for presheaves.
The pullbacks are specified pointwise and the restrictions carry
marked edges to marked edges. No cartesian-reflection claim is made.
-/

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace RzkBridge.C1MarkedTest.Restrict
universe u
abbrev atV {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (r : ℕ) (v : Vertices X r) :
    Vertices Y r := (f.app (op ⦋r⦌)).app (op ⦋0⦌) v

theorem square {A B C D : BisimplicialSet.{u}}
    {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D}
    (w : a ≫ b = c ≫ d) (r : ℕ) (v : Vertices A r) :
    atV b r (atV a r v) = atV d r (atV c r v) :=
  congrArg (fun f : A ⟶ D => atV f r v) w

section Domain
variable {X T N W X' T' N' W' : BisimplicialSet.{u}}
variable {p : X ⟶ T} {f : N ⟶ T} {x : W ⟶ X} {n : W ⟶ N}
variable {p' : X' ⟶ T'} {f' : N' ⟶ T'} {x' : W' ⟶ X'} {n' : W' ⟶ N'}
variable {sX : X ⟶ X'} {sT : T ⟶ T'} {sN : N ⟶ N'} {sW : W ⟶ W'}
variable (wp : sX ≫ p' = p ≫ sT) (wf : sN ≫ f' = f ≫ sT)
variable {m : Mode} {M : Marks X} {M' : Marks X'}
variable (hm : M.components ⊆ (M'.pull sX).components)
def mapTest (v : TestDomain m p f M) : TestDomain m p' f' M' where
  parameter := atV sN m.degree v.parameter
  domain := atV sX 1 v.domain
  marked := hm v.marked
  compatible := calc
    _ = atV sT 1 (atV p 1 v.domain) := square wp 1 v.domain
    _ = atV sT 1 (atV f 1 (m.edge v.parameter)) := congrArg (atV sT 1) v.compatible
    _ = atV f' 1 (atV sN 1 (m.edge v.parameter)) := (square wf 1 _).symm
    _ = _ := congrArg (atV f' 1) (m.edge_natural sN v.parameter)

theorem mapEdge (a : IsPullback x n p f) (b : IsPullback x' n' p' f')
    (wx : sW ≫ x' = x ≫ sX) (wn : sW ≫ n' = n ≫ sN) (v : TestDomain m p f M) :
    atV sW 1 (v.edge a) = (mapTest wp wf hm v).edge b := by
  apply Types.ext_of_isPullback ((b.app (op ⦋1⦌)).app (op ⦋0⦌))
  · exact (square wx 1 _).trans ((congrArg (atV sX 1) (v.edge_fst a)).trans
      ((mapTest wp wf hm v).edge_fst b).symm)
  · exact (square wn 1 _).trans ((congrArg (atV sN 1) (v.edge_snd a)).trans
      ((m.edge_natural sN v.parameter).trans ((mapTest wp wf hm v).edge_snd b).symm))
end Domain

section Old
variable {X T N W L V X' T' N' W' L' V' : BisimplicialSet.{u}}
variable {p : X ⟶ T} {f : N ⟶ T} {x : W ⟶ X} {n : W ⟶ N}
variable {p' : X' ⟶ T'} {f' : N' ⟶ T'} {x' : W' ⟶ X'} {n' : W' ⟶ N'}
variable {h : L ⟶ N} {l : V ⟶ L} {i : V ⟶ W} {h' : L' ⟶ N'} {l' : V' ⟶ L'} {i' : V' ⟶ W'}
variable {sX : X ⟶ X'} {sT : T ⟶ T'} {sN : N ⟶ N'} {sW : W ⟶ W'} {sL : L ⟶ L'}
variable (a : IsPullback x n p f) (t : IsPullback l i h n)
variable (a' : IsPullback x' n' p' f') (t' : IsPullback l' i' h' n')
variable (wp : sX ≫ p' = p ≫ sT) (wf : sN ≫ f' = f ≫ sT)
variable (wx : sW ≫ x' = x ≫ sX) (wn : sW ≫ n' = n ≫ sN)
variable (wh : sL ≫ h' = h ≫ sN)
variable {m : Mode} {M : Marks X} {M' : Marks X'}
variable (hm : M.components ⊆ (M'.pull sX).components)

include wp wf wx wn wh hm in
theorem leastImage :
    (leastMarks a t m M).components ⊆ ((leastMarks a' t' m M').pull sW).components := by
  intro z hz
  rcases hz with hid | ⟨v, rfl⟩
  · exact Or.inl (((Marks.identities W').pull sW).identities_le hid)
  · have compat : (l ≫ sL) ≫ h' = (i ≫ sW) ≫ n' := by
      simp only [Category.assoc, wh, wn]
      rw [← Category.assoc, t.w, Category.assoc]
    let sV := t'.lift (l ≫ sL) (i ≫ sW) compat
    have vl : sV ≫ l' = l ≫ sL := t'.lift_fst _ _ _
    have vi : sV ≫ i' = i ≫ sW := t'.lift_snd _ _ _
    have wold : sL ≫ (h' ≫ f') = (h ≫ f) ≫ sT := by
      rw [← Category.assoc, wh, Category.assoc, wf, Category.assoc]
    have vx : sV ≫ (i' ≫ x') = (i ≫ x) ≫ sX := by
      rw [← Category.assoc, vi, Category.assoc, wx, Category.assoc]
    let v' := mapTest wp wold hm v
    have ed := mapEdge wp wold hm (t.flip.paste_horiz a) (t'.flip.paste_horiz a') vx vl v
    refine Or.inr ⟨v', ?_⟩
    change SSet.mapπ₀ (edgeMap i') (SSet.π₀.mk (v'.edge _)) =
      SSet.mapπ₀ (edgeMap sW) (SSet.mapπ₀ (edgeMap i) (SSet.π₀.mk (v.edge _)))
    rw [show v'.edge _ = atV sV 1 (v.edge _) from ed.symm]
    change SSet.mapπ₀ (edgeMap i') (SSet.mapπ₀ (edgeMap sV) (SSet.π₀.mk (v.edge _))) = _
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply]
    change SSet.mapπ₀ (edgeMap (sV ≫ i')) _ = SSet.mapπ₀ (edgeMap (i ≫ sW)) _
    rw [vi]
end Old
end RzkBridge.C1MarkedTest.Restrict

open CategoryTheory Limits Opposite LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace RzkBridge.C1MarkedTest.Restrict
universe u v w
variable {I : Type w} [Category.{v} I] {X T N W L V : I ⥤ BisimplicialSet.{u}}
abbrev components (W : I ⥤ BisimplicialSet.{u}) : I ⥤ Type u :=
  W ⋙ (evaluation _ _).obj (op ⦋1⦌) ⋙ SSet.π₀Functor
variable {p : X ⟶ T} {f : N ⟶ T} {x : W ⟶ X} {n : W ⟶ N}
variable {h : L ⟶ N} {l : V ⟶ L} {i : V ⟶ W}
variable (a : ∀ c, IsPullback (x.app c) (n.app c) (p.app c) (f.app c))
variable (t : ∀ c, IsPullback (l.app c) (i.app c) (h.app c) (n.app c))
variable (m : Mode) (M : ∀ c, Marks (X.obj c))
variable (hm : ∀ {c d : I} (k : c ⟶ d), (M c).components ⊆ ((M d).pull (X.map k)).components)

/-- Restriction-stable least marks. For presheaves, take I to be the opposite
index. No inverse-image equality is required of either mark system. -/
noncomputable def leastSystem : Subfunctor (components W) where
  obj c := (leastMarks (a c) (t c) m (M c)).components
  map {c d} k := leastImage (a c) (t c) (a d) (t d)
    (p.naturality k) (f.naturality k) (x.naturality k) (n.naturality k)
    (h.naturality k) (hm k)

/-- The universal property is among all subfunctors on the same total;
the supplied old probe and the horizontal identities are not varied. -/
theorem leastSystem_le_iff (Q : Subfunctor (components W)) :
    leastSystem a t m M hm ≤ Q ↔
      (∀ c, identityComponents (W.obj c) ⊆ Q.obj c) ∧
      (∀ c, oldComponents (mode := m) (MX := M c) (a c) (t c) ⊆ Q.obj c) := by
  constructor
  · intro e
    exact ⟨fun c z hz => e c (Or.inl hz), fun c z hz => e c (Or.inr hz)⟩
  · rintro ⟨hid, hold⟩ c z (hz | hz)
    · exact hid c hz
    · exact hold c hz
end RzkBridge.C1MarkedTest.Restrict
