import NativeYonedaCoefficient
import NativeYonedaRelativeDiscreteness
import NativeYonedaDiscreteEvaluation
open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Staged.RelativeFamilies
open Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev VerticalDetermined {X E : BisimplicialSet.{u}} (p : E ⟶ X) :=
  ∀ n, RelativeFlat.Determined (p.app n)
theorem stationary {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)
    (h : VerticalDetermined p) {M I : SSet.{u}} {s t : I _⦋0⦌}
    (edge : SSet.Edge s t) (H : M ⊗ I ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    lift (𝟙 M) (SSet.const s) ≫ H = lift (𝟙 M) (SSet.const t) ≫ H := by
  apply (verticalSliceMappingSpaceHomEquiv p _ M).injective
  apply Subtype.ext
  rw [native_reparam,native_reparam]
  apply NatTrans.ext; funext n
  let F := (verticalSliceMappingSpaceHomEquiv p (fatProjection X a) (M ⊗ I)) H
  exact RelativeFlat.stationary (p.app n) (h n) edge ((fatRepresentable X a).obj n) M
    (F.val.app n) ((fatProjection X a).app n) (NatTrans.congr_app F.property n)
/-- Parameterwise simplex-uniqueness relative to X is enough; the total E
can have arbitrary vertical variation inherited from the base X. -/
theorem iso {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)
    (hp : IsReedyLeftFibration p) (h : VerticalDetermined p) : IsIso (universal a p) := by
  obtain ⟨s,H,hs,h₀,h₁,_⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms (Prefix.evaluation_any a p hp)
  refine ⟨⟨s,?_,hs⟩⟩
  exact h₀.symm.trans ((stationary a p h SSet.coherentIso.hom H).trans h₁)
theorem inverse_natural {X E E' : BisimplicialSet.{u}} (a : Vertex X) {p : E ⟶ X} {q : E' ⟶ X}
    (g : E ⟶ E') (over : g ≫ q = p) (hq : IsReedyLeftFibration q) (hr : VerticalDetermined q)
    (ip : V a p ⟶ D a p) (iq : V a q ⟶ D a q)
    (sp : ip ≫ universal a p = 𝟙 _) (sq : iq ≫ universal a q = 𝟙 _) :
    ip ≫ Coefficient.mapD a g over = Coefficient.mapV a g over ≫ iq := by
  let : IsIso (universal a q) := iso a q hq hr
  apply (cancel_mono (universal a q)).1
  rw [Category.assoc,Coefficient.square,← Category.assoc,sp,Category.id_comp,Category.assoc,sq,Category.comp_id]
theorem strict_unique {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)
    (hp : IsReedyLeftFibration p) (h : VerticalDetermined p) {K : SSet.{u}}
    (F G : direct a p K) (same : result a p F = result a p G) : F = G := by
  let : IsIso (universal a p) := iso a p hp h
  apply (toMapping a p K).injective
  apply (cancel_mono (universal a p)).1
  simpa only [exact_map,← evaluated] using same
end
end NativeYoneda.Staged.RelativeFamilies
#print axioms NativeYoneda.Staged.RelativeFamilies.iso
#print axioms NativeYoneda.Staged.RelativeFamilies.inverse_natural
