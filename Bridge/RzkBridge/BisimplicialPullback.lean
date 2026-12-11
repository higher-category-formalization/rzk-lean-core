module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

/-!
# Small Reedy displays under base change

The fiber comparison uses the two legs of an actual cartesian square.
Evaluating at both simplicial degrees yields a pullback of types.
-/

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u v

abbrev Degree := SimplexCategoryᵒᵖ

/-- Evaluation at one horizontal and one vertical degree. -/
def bidegree (m n : Degree) : BisimplicialSet.{u} ⥤ Type u :=
  (evaluation Degree SSet.{u}).obj m ⋙ (evaluation Degree (Type u)).obj n

instance (m n : Degree) : PreservesLimits (bidegree.{u} m n) := by
  unfold bidegree
  infer_instance

/-- The actual fiber of a projection over a bisimplex. -/
abbrev Fiber {E B : BisimplicialSet.{u}} (p : E ⟶ B) {m n : Degree}
    (b : (B.obj m).obj n) :=
  {e : (E.obj m).obj n // (p.app m).app n e = b}

section Cartesian

variable {P E X B : BisimplicialSet.{u}}
variable {a : P ⟶ E} {p : P ⟶ X} {f : E ⟶ B} {σ : X ⟶ B}

/-- Projection to the original display identifies the two fibers. The
inverse is fixed by the original point and the specified base bisimplex. -/
noncomputable def fiberEquiv (h : IsPullback a p f σ) {m n : Degree}
    (x : (X.obj m).obj n) : Fiber p x ≃ Fiber f ((σ.app m).app n x) := by
  let hp := h.map (bidegree.{u} m n)
  let forward : Fiber p x → Fiber f ((σ.app m).app n x) := fun y =>
    ⟨(a.app m).app n y.1, (ConcreteCategory.congr_hom hp.w y.1).trans
      (congrArg ((σ.app m).app n ·) y.2)⟩
  refine Equiv.ofBijective forward ⟨?_, ?_⟩
  · intro y z he
    apply Subtype.ext
    exact Types.ext_of_isPullback hp (congrArg Subtype.val he) (y.2.trans z.2.symm)
  · intro y
    obtain ⟨z, hz, hbase⟩ := Types.exists_of_isPullback hp y.1 x y.2
    exact ⟨⟨z, hbase⟩, Subtype.ext hz⟩

theorem fiberEquiv_apply (h : IsPullback a p f σ) {m n : Degree}
    (x : (X.obj m).obj n) (y : Fiber p x) :
    (fiberEquiv h x y).1 = (a.app m).app n y.1 := rfl

theorem fiberEquiv_symm_fst (h : IsPullback a p f σ) {m n : Degree}
    (x : (X.obj m).obj n) (y : Fiber f ((σ.app m).app n x)) :
    (a.app m).app n ((fiberEquiv h x).symm y).1 = y.1 :=
  congrArg Subtype.val ((fiberEquiv h x).apply_symm_apply y)

theorem fiberEquiv_symm_snd (h : IsPullback a p f σ) {m n : Degree}
    (x : (X.obj m).obj n) (y : Fiber f ((σ.app m).app n x)) :
    (p.app m).app n ((fiberEquiv h x).symm y).1 = x :=
  ((fiberEquiv h x).symm y).2

end Cartesian

/-- Restrict a bisimplex in the two simplicial directions. -/
def mapCell (X : BisimplicialSet.{u}) {m m' n n' : Degree}
    (α : m ⟶ m') (β : n ⟶ n') (x : (X.obj m).obj n) : (X.obj m').obj n' :=
  (X.obj m').map β ((X.map α).app n x)

theorem mapCell_natural {E B : BisimplicialSet.{u}} (p : E ⟶ B) {m m' n n' : Degree}
    (α : m ⟶ m') (β : n ⟶ n') (e : (E.obj m).obj n) :
    (p.app m').app n' (mapCell E α β e) = mapCell B α β ((p.app m).app n e) := by
  have he := congrArg (fun k : E.obj m ⟶ B.obj m' => k.app n e) (p.naturality α)
  exact (ConcreteCategory.congr_hom ((p.app m').naturality β) ((E.map α).app n e)).trans
    (congrArg ((B.obj m').map β ·) he)

def mapFiber {E B : BisimplicialSet.{u}} (p : E ⟶ B) {m m' n n' : Degree}
    (α : m ⟶ m') (β : n ⟶ n') {b : (B.obj m).obj n} (e : Fiber p b) :
    Fiber p (mapCell B α β b) :=
  ⟨mapCell E α β e.1, (mapCell_natural p α β e.1).trans (congrArg (mapCell B α β) e.2)⟩

def Fiber.transport {E B : BisimplicialSet.{u}} {p : E ⟶ B} {m n : Degree}
    {b b' : (B.obj m).obj n} (h : b = b') (e : Fiber p b) : Fiber p b' :=
  ⟨e.1, e.2.trans h⟩

theorem fiberEquiv_natural {P E X B : BisimplicialSet.{u}}
    {a : P ⟶ E} {p : P ⟶ X} {f : E ⟶ B} {σ : X ⟶ B}
    (h : IsPullback a p f σ) {m m' n n' : Degree} (α : m ⟶ m') (β : n ⟶ n')
    {x : (X.obj m).obj n} (e : Fiber p x) :
    (fiberEquiv h (mapCell X α β x) (mapFiber p α β e)).transport (mapCell_natural σ α β x) =
      mapFiber f α β (fiberEquiv h x e) :=
  Subtype.ext (mapCell_natural a α β e.1)

theorem fiberEquiv_symm_natural {P E X B : BisimplicialSet.{u}}
    {a : P ⟶ E} {p : P ⟶ X} {f : E ⟶ B} {σ : X ⟶ B}
    (h : IsPullback a p f σ) {m m' n n' : Degree} (α : m ⟶ m') (β : n ⟶ n')
    {x : (X.obj m).obj n} (e : Fiber f ((σ.app m).app n x)) :
    mapFiber p α β ((fiberEquiv h x).symm e) =
      (fiberEquiv h (mapCell X α β x)).symm
        ((mapFiber f α β e).transport (mapCell_natural σ α β x).symm) := by
  apply (fiberEquiv h (mapCell X α β x)).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  have hn := congrArg Subtype.val (fiberEquiv_natural h α β ((fiberEquiv h x).symm e))
  simpa only [Fiber.transport, Equiv.apply_symm_apply] using hn

/-- A componentwise cardinal bound for the fibers of a Reedy display. -/
structure SmallReedyDisplay (B : BisimplicialSet.{u}) (κ : Cardinal.{v}) where
  total : BisimplicialSet.{u}
  proj : total ⟶ B
  reedy : IsReedyFibration proj
  small : ∀ {m n : Degree} (b : (B.obj m).obj n),
    Cardinal.lift.{v} (Cardinal.mk (Fiber proj b)) < Cardinal.lift.{u} κ

structure CartesianDisplay {X B : BisimplicialSet.{u}} {κ : Cardinal.{v}}
    (A : SmallReedyDisplay B κ) (σ : X ⟶ B) where
  display : SmallReedyDisplay X κ
  original : display.total ⟶ A.total
  cartesian : IsPullback original display.proj A.proj σ

/-- Pull back the Reedy fibration and transport its fiber bound, including the universe lifts. -/
def SmallReedyDisplay.baseChange {P X B : BisimplicialSet.{u}} {κ : Cardinal.{v}}
    (A : SmallReedyDisplay B κ) {σ : X ⟶ B} {a : P ⟶ A.total} {p : P ⟶ X}
    (h : IsPullback a p A.proj σ) : CartesianDisplay A σ where
  display := {
    total := P
    proj := p
    reedy := isReedyFibration_of_isPullback h A.reedy
    small := fun b => by
      rw [Cardinal.mk_congr (fiberEquiv h b)]
      exact A.small _ }
  original := a
  cartesian := h

end RzkBridge
