import NativeYonedaAnyBase
import NativeYonedaCoefficient
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged.Coefficient
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E E' E'' : BisimplicialSet.{u}} (a : Vertex X) {p : E ⟶ X} {q : E' ⟶ X} {s : E'' ⟶ X}
variable (f : E ⟶ E') (hf : f ≫ q = p)

/-- For any globally chosen inverse sections, both ways around the inverse
naturality square are homotopic *over exactly* the map of fibers. -/
theorem inverse_naturality_any (hq : IsReedyLeftFibration q)
    (ip : V a p ⟶ D a p) (iq : V a q ⟶ D a q)
    (hp : ip ≫ universal a p = 𝟙 _) (hq' : iq ≫ universal a q = 𝟙 _) :
    ∃ H : V a p ⊗ SSet.coherentIso.{u} ⟶ D a q,
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = ip ≫ mapD a f hf ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = mapV a f hf ≫ iq ∧
      H ≫ universal a q = fst _ _ ≫ mapV a f hf := by
  apply SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms (Prefix.evaluation_any a q hq)
  · rw [Category.assoc,square,← Category.assoc,hp,Category.id_comp]
  · rw [Category.assoc,hq',Category.comp_id]
end
end NativeYoneda.Staged.Coefficient
#print axioms NativeYoneda.Staged.Coefficient.inverse_naturality_any
