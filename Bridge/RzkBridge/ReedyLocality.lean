module

public import RzkBridge.BisimplicialPullback
public import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
public import LeanFormalizations.CompleteSegalSpaces.VerticalSimplexAdjunction

/-!
# Locality of small Reedy displays

Exterior boundary–horn tests have representable codomain. Their solutions can
therefore be obtained in pullbacks to bisimplices. The identity pair of a
representable also suffices to recover the actual fiber over the given cell.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge

universe u v

/-- The bisimplex representing evaluation in bidegree `(m,n)`. -/
abbrev bisimplex (m n : ℕ) : BisimplicialSet.{u} :=
  (simplicialSpaceExternalProduct.obj (Δ[m] : SSet.{u})).obj Δ[n]

variable {E B : BisimplicialSet.{u}}

/-- Project a solution of the base-changed lifting problem back to the given square. -/
private theorem lifting_of_pullbacks {P Q : BisimplicialSet.{u}} (j : P ⟶ Q) (p : E ⟶ B)
    (h : ∀ b : Q ⟶ B, HasLiftingProperty j (pullback.fst b p)) :
    HasLiftingProperty j p := by
  refine ⟨fun {a b} sq => ?_⟩
  let s : CommSq (pullback.lift j a sq.w.symm) j (pullback.fst b p) (𝟙 Q) :=
    ⟨by rw [pullback.lift_fst, Category.comp_id]⟩
  let : s.HasLift := (h b).sq_hasLift s
  exact CommSq.HasLift.mk'
    { l := s.lift ≫ pullback.snd b p
      fac_left := by rw [← Category.assoc, s.fac_left, pullback.lift_snd]
      fac_right := by rw [Category.assoc, ← pullback.condition, ← Category.assoc,
        s.fac_right, Category.id_comp] }

/-- Relative Reedy fibrancy can be tested over all bisimplices of the base. -/
theorem isReedyFibration_iff_bisimplex (p : E ⟶ B) :
    IsReedyFibration p ↔ ∀ m n : ℕ, ∀ b : bisimplex m n ⟶ B,
      IsReedyFibration (pullback.fst b p) := by
  constructor
  · intro hp m n b
    exact isReedyFibration_of_isPullback (IsPullback.of_hasPullback b p).flip hp
  · intro h
    apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp p).mpr
    intro P Q j hj
    apply lifting_of_pullbacks j p
    intro b
    apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mp _ j hj
    rcases hj with ⟨⟨m, n, i⟩⟩
    exact h m (n + 1) b

/-- The pair of identity simplices. -/
def bisimplexId (m n : ℕ) : ((bisimplex.{u} m n).obj (op ⦋m⦌)).obj (op ⦋n⦌) :=
  (SSet.yonedaEquiv (𝟙 Δ[m]), SSet.yonedaEquiv (𝟙 Δ[n]))

/-- The bisimplicial Yoneda equivalence. -/
def bisimplexEquiv (m n : ℕ) (B : BisimplicialSet.{u}) :
    (bisimplex m n ⟶ B) ≃ (B.obj (op ⦋m⦌)).obj (op ⦋n⦌) :=
  ((verticalSimplexAdjunction n).homEquiv Δ[m] B).trans SSet.yonedaEquiv

/-- A cell gives a map from the corresponding bisimplex. -/
def bisimplexMap {m n : ℕ} (x : (B.obj (op ⦋m⦌)).obj (op ⦋n⦌)) :
    bisimplex m n ⟶ B :=
  (bisimplexEquiv m n B).symm x

theorem bisimplexMap_id {m n : ℕ} (x : (B.obj (op ⦋m⦌)).obj (op ⦋n⦌)) :
    ((bisimplexMap x).app (op ⦋m⦌)).app (op ⦋n⦌) (bisimplexId m n) = x := by
  let y := (SSet.yonedaEquiv (X := (horizontalColumnFunctor n).obj B)
    (n := ⦋m⦌)).symm x
  change (((verticalSimplexAdjunction n).counit.app B).app (op ⦋m⦌)).app (op ⦋n⦌)
    (y.app _ (SSet.yonedaEquiv (𝟙 Δ[m])), SSet.yonedaEquiv (𝟙 Δ[n])) = x
  rw [verticalSimplexAdjunction_counit_app_apply, SSet.yonedaEquiv_symm_app_id]
  exact SSet.yonedaEquiv_symm_app_id (X := (horizontalColumnFunctor n).obj B) (n := m) x

/-- The adjunction evaluates a bisimplex map at the pair of identities. -/
theorem bisimplexEquiv_apply {m n : ℕ} (b : bisimplex m n ⟶ B) :
    bisimplexEquiv m n B b = (b.app (op ⦋m⦌)).app (op ⦋n⦌) (bisimplexId m n) := by
  obtain ⟨x, rfl⟩ := (bisimplexEquiv m n B).symm.surjective b
  rw [Equiv.apply_symm_apply]
  exact (bisimplexMap_id x).symm

/-- A cardinal bound on all actual fibers, with independent universes for
the cardinal and the bisimplicial sets. -/
def HasSmallFibers (p : E ⟶ B) (κ : Cardinal.{v}) : Prop :=
  ∀ {m n : Degree} (x : (B.obj m).obj n),
    Cardinal.lift.{v} (Cardinal.mk (Fiber p x)) < Cardinal.lift.{u} κ

/-- A single fiber per bisimplex suffices to detect the bound. -/
theorem hasSmallFibers_iff_bisimplexId (p : E ⟶ B) (κ : Cardinal.{v}) :
    HasSmallFibers p κ ↔ ∀ m n : ℕ, ∀ b : bisimplex m n ⟶ B,
      Cardinal.lift.{v} (Cardinal.mk (Fiber (pullback.fst b p) (bisimplexId m n))) <
        Cardinal.lift.{u} κ := by
  constructor
  · intro h m n b
    rw [Cardinal.mk_congr (fiberEquiv (IsPullback.of_hasPullback b p).flip (bisimplexId m n))]
    exact h _
  · intro h m n x
    have hx := h m.unop.len n.unop.len (bisimplexMap x)
    rw [Cardinal.mk_congr (fiberEquiv (IsPullback.of_hasPullback (bisimplexMap x) p).flip
      (bisimplexId m.unop.len n.unop.len)), bisimplexMap_id] at hx
    exact hx

/-- Pullbacks to representables preserve and reflect the actual fiber bound. -/
theorem hasSmallFibers_iff_bisimplex (p : E ⟶ B) (κ : Cardinal.{v}) :
    HasSmallFibers p κ ↔ ∀ m n : ℕ, ∀ b : bisimplex m n ⟶ B,
      HasSmallFibers (pullback.fst b p) κ := by
  constructor
  · intro h m n b i j x
    rw [Cardinal.mk_congr (fiberEquiv (IsPullback.of_hasPullback b p).flip x)]
    exact h _
  · intro h
    exact (hasSmallFibers_iff_bisimplexId p κ).mpr fun m n b => h m n b (bisimplexId m n)

/-- The two obligations on a fixed projection in `SmallReedyDisplay`
are equivalent to those obligations on its representable pullbacks. -/
theorem smallReedyDisplay_iff_bisimplex (p : E ⟶ B) (κ : Cardinal.{v}) :
    (IsReedyFibration p ∧ HasSmallFibers p κ) ↔ ∀ m n : ℕ, ∀ b : bisimplex m n ⟶ B,
      IsReedyFibration (pullback.fst b p) ∧ HasSmallFibers (pullback.fst b p) κ := by
  rw [isReedyFibration_iff_bisimplex, hasSmallFibers_iff_bisimplex]
  exact ⟨fun h m n b => ⟨h.1 m n b, h.2 m n b⟩,
    fun h => ⟨fun m n b => (h m n b).1, fun m n b => (h m n b).2⟩⟩

/-- Local displays may be given by any cartesian squares over the bisimplices.
The maps into the fixed total space witness every comparison. -/
theorem smallReedyDisplay_iff_cartesianBisimplex (p : E ⟶ B) (κ : Cardinal.{v}) :
    (IsReedyFibration p ∧ HasSmallFibers p κ) ↔ ∀ m n : ℕ, ∀ b : bisimplex m n ⟶ B,
      ∃ A : SmallReedyDisplay (bisimplex.{u} m n) κ, ∃ a : A.total ⟶ E,
        IsPullback a A.proj p b := by
  rw [smallReedyDisplay_iff_bisimplex]
  constructor
  · intro h m n b
    obtain ⟨hr, hs⟩ := h m n b
    exact ⟨⟨_, pullback.fst b p, hr, hs⟩, pullback.snd b p, (IsPullback.of_hasPullback b p).flip⟩
  · intro h m n b
    obtain ⟨A, a, ha⟩ := h m n b
    have outer : IsPullback (pullback.snd b p) (pullback.fst b p) p (𝟙 _ ≫ b) := by
      rw [Category.id_comp]
      exact (IsPullback.of_hasPullback b p).flip
    let D := (A.baseChange (outer.of_right' ha)).display
    exact ⟨D.reedy, D.small⟩

end RzkBridge
