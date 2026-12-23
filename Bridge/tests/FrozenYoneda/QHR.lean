import QGY
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHR
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E : BisimplicialSet.{u}} (p : E ⟶ X)
abbrev D := pullback (QFM.initial X ⦋1⦌) (p.app (op ⦋0⦌))
abbrev q : QFH.row E 1 ⟶ D p := initialVertexPullbackMap p 1
abbrev ids : QFH.row E 0 ⟶ D p := E.σ 0 ≫ q p
theorem source_id : E.σ 0 ≫ QFM.initial E ⦋1⦌ = 𝟙 _ := by
  rw [QFM.initial_one]
  exact SimplicialObject.δ_comp_σ_succ' E rfl
theorem target_id : E.σ 0 ≫ E.δ (0 : Fin 2) = 𝟙 _ :=
  SimplicialObject.δ_comp_σ_self' E rfl
structure Choice where
  center : D p ⟶ QFH.row E 1
  section_eq : center ≫ q p = 𝟙 _
  identity_eq : ids p ≫ center = E.σ 0
/-- Choose covariant lifts *on the entire simplicial family* of identity
inputs in advance, by inclusions already split by projection to the source.
No assumption of objectwise uniqueness or chosen cleavage is used. -/
theorem exists_choice (hp : IsReedyLeftFibration p) : Nonempty (Choice p) := by
  have i : ids p ≫ pullback.snd _ _ = 𝟙 _ := by
    dsimp only [ids,q]; rw [Category.assoc, initialVertexPullbackMap_snd]; exact source_id
  have : IsSplitMono (ids p) := ⟨⟨pullback.snd _ _,i⟩⟩
  have : HasLiftingProperty (ids p) (q p) :=
    ((isReedyLeftFibration_iff_initialVertexPullback p).1 hp).2 1 _ (inferInstanceAs (Mono _))
  let sq : CommSq (E.σ 0) (ids p) (q p) (𝟙 _) := ⟨(Category.comp_id _).symm⟩
  exact ⟨⟨sq.lift,sq.fac_right,sq.fac_left⟩⟩
variable (c : Choice p)
def transport : D p ⟶ QFH.row E 0 := c.center ≫ E.δ 0
/-- The endpoint operation on the chosen center over a base arrow is strictly
unital on the identity family; this is about the model choice, not judgmental
computation of an imported synthetic proof. -/
theorem transport_id : ids p ≫ transport p c = 𝟙 _ := by
  rw [transport,← Category.assoc,c.identity_eq,target_id]
theorem transport_over : transport p c ≫ p.app (op ⦋0⦌) =
    pullback.fst _ _ ≫ X.δ 0 := by
  have b := congrArg (· ≫ pullback.fst _ _) c.section_eq
  simp only [Category.assoc,q,initialVertexPullbackMap_fst,Category.id_comp] at b
  have h : E.δ (0 : Fin 2) ≫ p.app (op ⦋0⦌) = p.app (op ⦋1⦌) ≫ X.δ 0 := p.naturality _
  dsimp only [transport]; rw [Category.assoc,h,← Category.assoc,b]
/-- At *any* simplicial parameter, the concrete center and any actual
candidate lift of the same pair are connected over that very pair, so source
and underlying arrow stay fixed along the whole coherent homotopy. -/
theorem compare (hp : IsReedyLeftFibration p) {K : SSet.{u}}
    (b : K ⟶ D p) (v : K ⟶ QFH.row E 1) (hv : v ≫ q p = b) :
    ∃ H : K ⊗ SSet.coherentIso.{u} ⟶ QFH.row E 1,
      lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ H = b ≫ c.center ∧
      lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ H = v ∧
      H ≫ q p = fst K _ ≫ b :=
  SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (((isReedyLeftFibration_iff_initialVertexPullback p).1 hp).2 1)
    (by rw [Category.assoc,c.section_eq,Category.comp_id]) hv
#print axioms exists_choice
#print axioms transport_id
#print axioms transport_over
#print axioms compare
end
end QHR
