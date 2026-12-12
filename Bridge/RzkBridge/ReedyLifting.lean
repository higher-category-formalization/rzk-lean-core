module

public import RzkBridge.ReedyLocality
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Reedy fibrancy by extension over boundary–horn generators

The terminal map reduces the relative lifting theorem of
`LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting`
to an extension test for an arbitrary bisimplicial set. Each generator is
monic because in each bidegree its domain is the union of two subobjects
of a product of sets.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial SSet.modelCategoryQuillen

namespace RzkBridge

universe u

/-- The relative matching test over a terminal object is the ordinary matching test. -/
theorem isReedyFibrant_iff_of_isTerminal {B T : BisimplicialSet.{u}} (p : B ⟶ T)
    (hT : IsTerminal T) : IsReedyFibrant B ↔ IsReedyFibration p := by
  apply forall_congr'
  intro n
  let G := horizontalWeightedLimits.{u}.obj (op ∂Δ[n])
  let : G.IsRightAdjoint := (simplicialSpaceExternalProductAdjunction.adj ∂Δ[n]).isRightAdjoint
  let : IsIso (matchingMap T n) := isIso_of_isTerminal
    (hT.isTerminalObj ((evaluation Degree SSet.{u}).obj (op ⦋n⦌)) _)
    (hT.isTerminalObj G _) _
  let f := horizontalWeightedLimitMap p (∂Δ[n] : SSet.{u})
  let g := matchingMap T n
  let : IsIso (pullback.fst f g) := (IsPullback.of_hasPullback f g).isIso_fst_of_isIso
  have fac : relativeMatchingMap p n ≫ pullback.fst f g = matchingMap B n :=
    pullback.lift_fst _ _ _
  rw [fibration_iff, fibration_iff, ← fac, (fibrations SSet).cancel_right_of_respectsIso]

/-- A bisimplicial set is Reedy fibrant exactly when maps out of the domains
of all exterior boundary–horn generators extend over the corresponding bisimplex. -/
theorem isReedyFibrant_iff_extends (B : BisimplicialSet.{u}) :
    IsReedyFibrant B ↔ ∀ ⦃X Y : BisimplicialSet.{u}⦄ (j : X ⟶ Y),
      reedyGeneratingTrivialCofibrations j → ∀ f : X ⟶ B, ∃ g : Y ⟶ B, j ≫ g = f := by
  rw [isReedyFibrant_iff_of_isTerminal (terminal.from B) terminalIsTerminal,
    isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp]
  constructor
  · intro h X Y j hj f
    let s : CommSq f j (terminal.from B) (terminal.from Y) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    let : s.HasLift := (h j hj).sq_hasLift s
    exact ⟨s.lift, s.fac_left⟩
  · intro h X Y j hj
    refine ⟨fun {f _} _ => ?_⟩
    obtain ⟨g, hg⟩ := h j hj f
    exact CommSq.HasLift.mk' ⟨g, hg, terminalIsTerminal.hom_ext _ _⟩

private theorem mono_productUnion {A B C D P : Type u} (i : A ⟶ B) (j : C ⟶ D)
    [Mono i] [Mono j] {r : B × C ⟶ P} {b : A × D ⟶ P} {k : P ⟶ B × D}
    (sq : IsPushout (↾Prod.map i id) (↾Prod.map id j) r b)
    (hr : r ≫ k = ↾Prod.map id j) (hb : b ≫ k = ↾Prod.map i id) : Mono k := by
  have pb : IsPullback (↾Prod.map i (id (α := C))) (↾Prod.map (id (α := A)) j)
      (↾Prod.map (id (α := B)) j) (↾Prod.map i (id (α := D))) := by
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨rfl, ?_, ?_⟩
    · exact fun _ _ h => ((injective_of_mono i).prodMap Function.injective_id) h.1
    · rintro ⟨x, y⟩ ⟨z, w⟩ e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (x, j y) = (i z, w) from e)
      exact ⟨(z, y), rfl, rfl⟩
  have : Mono (↾Prod.map (id (α := B)) j) :=
    (mono_iff_injective _).mpr (Function.injective_id.prodMap (injective_of_mono j))
  exact Types.mono_of_isPushout_of_isPullback sq pb hr hb fun _ _ _ _ e =>
    ((injective_of_mono i).prodMap Function.injective_id) e

private theorem mono_externalPushoutProduct {K L A B : SSet.{u}} (i : K ⟶ L) (j : A ⟶ B)
    [Mono i] [Mono j] :
    Mono (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct i j).ι := by
  let P := Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct i j
  refine (NatTrans.mono_iff_mono_app P.ι).mpr fun m =>
    (NatTrans.mono_iff_mono_app _).mpr fun n => ?_
  exact mono_productUnion (i.app m) (j.app n) ((P.isPushout.app m).app n)
    (NatTrans.congr_app (NatTrans.congr_app P.inl_ι m) n)
    (NatTrans.congr_app (NatTrans.congr_app P.inr_ι m) n)

/-- Every exterior boundary–horn generator is a monomorphism. -/
theorem mono_of_reedyGeneratingTrivialCofibrations {X Y : BisimplicialSet.{u}} {j : X ⟶ Y}
    (hj : reedyGeneratingTrivialCofibrations j) : Mono j := by
  rcases hj with ⟨⟨m, n, i⟩⟩
  exact mono_externalPushoutProduct (SSet.boundary m).ι (SSet.horn (n + 1) i).ι

end RzkBridge
