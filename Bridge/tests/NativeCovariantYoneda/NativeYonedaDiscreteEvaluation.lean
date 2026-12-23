import NativeYonedaDiscreteParameters
import NativeYonedaOrdinaryEvaluation
open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.FlatFamilies
open Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev VerticalLocallyConstant (E : BisimplicialSet.{u}) := ∀ n, Flat.LocallyConstant (E.obj n)
theorem stationary {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)
    (hE : VerticalLocallyConstant E) {M I : SSet.{u}} {s t : I _⦋0⦌}
    (edge : SSet.Edge s t) (H : M ⊗ I ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    lift (𝟙 M) (SSet.const s) ≫ H = lift (𝟙 M) (SSet.const t) ≫ H := by
  apply (verticalSliceMappingSpaceHomEquiv p _ M).injective
  apply Subtype.ext
  rw [native_reparam,native_reparam]
  apply NatTrans.ext; funext n
  let F := ((verticalSliceMappingSpaceHomEquiv p (fatProjection X a) (M ⊗ I)) H).val
  exact Flat.stationary (hE n) edge ((fatRepresentable X a).obj n) M (F.app n)
/-- For a genuinely vertically discrete Reedy-left total space, the native
identity-evaluation map is an *isomorphism*, not just a trivial Kan fibration. -/
theorem iso {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)
    (hp : IsReedyLeftFibration p) (hE : VerticalLocallyConstant E) : IsIso (universal a p) := by
  obtain ⟨s,H,hs,h₀,h₁,_⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms (Prefix.evaluation_any a p hp)
  refine ⟨⟨s,?_,hs⟩⟩
  exact h₀.symm.trans ((stationary a p hE SSet.coherentIso.hom H).trans h₁)
/-- A prescribed value determines the entire staged Π term strictly at every
new vertical parameter, not just after a choice of homotopy class. -/
theorem strict_unique {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)
    (hp : IsReedyLeftFibration p) (hE : VerticalLocallyConstant E) {K : SSet.{u}}
    (F G : direct a p K) (same : result a p F = result a p G) : F = G := by
  let : IsIso (universal a p) := iso a p hp hE
  apply (toMapping a p K).injective
  apply (cancel_mono (universal a p)).1
  simpa only [exact_map,← evaluated] using same

theorem fat_ordinary_const (C : Type u) [SmallCategory C] (b : Vertex (Ordinary.base C)) :
    VerticalLocallyConstant (fatRepresentable (Ordinary.base C) b) := by
  let X := Ordinary.base C
  intro n d e θ
  let g := (pointedColumns X b).map θ
  have right : IsIso g.right := by
    have w : g.right = 𝟙 (nerve C) := by ext q x; rfl
    exact w.symm ▸ (Iso.refl (nerve C)).isIso_hom
  let : IsIso ((Under.forget _).map g) := right
  let : IsIso g := isIso_of_reflects_iso g (Under.forget _)
  let : IsIso (Pointed.H.map g) := Functor.map_isIso Pointed.H g
  exact NatIso.isIso_app_of_isIso (Pointed.H.map g) n
theorem ordinary_iso (C : Type u) [SmallCategory C] (a b : Vertex (Ordinary.base C)) :
    IsIso (universal a (fatProjection (Ordinary.base C) b)) :=
  iso _ _ (Ordinary.left C b) (fat_ordinary_const C b)
end
end NativeYoneda.Staged.FlatFamilies
#print axioms NativeYoneda.Staged.FlatFamilies.iso
#print axioms NativeYoneda.Staged.FlatFamilies.strict_unique
#print axioms NativeYoneda.Staged.FlatFamilies.ordinary_iso
