import QFU
import QFS
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QFW
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev last (n : ℕ) : Vertex (QFT.X n) := SSet.stdSimplex.obj₀Equiv.symm (Fin.last n)
theorem last_chart (m : ℕ) : IsIso (covariantRepresentableIdentityMap (QFT.X m) (last m)) := by
  let X := QFT.X m
  let a := last m
  let A := QFH.rep X a
  let i := covariantRepresentableIdentityMap X a
  apply (NatTrans.isIso_iff_isIso_app i).2; intro b
  apply (NatTrans.isIso_iff_isIso_app _).2; intro d
  apply (isIso_iff_bijective _).2
  let n := b.unop.len
  let c := covariantRepresentableObjEquiv X a n d
  have rigid (s : (A.obj b).obj d) (k : Fin (n+2)) :
      SSet.stdSimplex.asOrderHom (c s).val k = Fin.last m := by
    apply le_antisymm (Fin.le_last _)
    have first : SSet.stdSimplex.asOrderHom (c s).val 0 = Fin.last m :=
      congrArg (fun x => SSet.stdSimplex.asOrderHom x 0) (c s).property
    exact first ▸ (SSet.stdSimplex.asOrderHom (c s).val).monotone (Fin.zero_le k)
  constructor
  · intro s t _
    apply SSet.stdSimplex.objEquiv.injective
    exact SimplexCategory.isTerminalZero.hom_ext _ _
  · intro y
    let t := ((vertexObjectIsTerminal.from A).app b).app d y
    refine ⟨t,?_⟩
    apply c.injective; apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    exact (rigid ((i.app b).app d t) k).trans (rigid y k).symm
theorem inc_iso {X : BisimplicialSet.{0}} (a : Vertex X) (hi : IsIso (covariantRepresentableIdentityMap X a)) (K : SSet.{0}) :
    IsIso (QFK.inc X a K) := by
  let T := verticalParameter K
  let i := covariantRepresentableIdentityMap X a
  let z := QFU.zIso K
  let e := (tensorRight T).mapIso (asIso i)
  have h : QFK.inc X a K = z.hom ≫ e.hom := by
    change lift ((vertexObjectIsTerminal.from T) ≫ i) (𝟙 T) =
      lift (vertexObjectIsTerminal.from T) (𝟙 T) ≫ (i ▷ T)
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h]
  infer_instance
theorem eval_iso {X E : BisimplicialSet.{0}} (p : E ⟶ X) (a : Vertex X) (hi : IsIso (covariantRepresentableIdentityMap X a)) :
    IsIso (QFQ.ev p a) := by
  apply isIso_of_yoneda_map_bijective
  intro K
  have := inc_iso a hi K
  constructor
  · intro φ ψ h
    change φ ≫ QFQ.ev p a = ψ ≫ QFQ.ev p a at h
    apply (verticalSliceMappingSpaceHomEquiv p (QFH.π X a) K).injective; apply Subtype.ext
    change QFL.unc φ = QFL.unc ψ
    apply (cancel_epi (QFK.inc X a K)).mp
    apply QFS.vext
    simp only [NatTrans.comp_app]
    exact (QFM.identityLift p a φ).trans ((congrArg (fun t => t ≫ pullback.fst _ _) h).trans (QFM.identityLift p a ψ).symm)
  · intro y
    exact QFQ.sectionAt p a inferInstance y
/-- Unlike the initial-vertex result, *every* coefficient works here, and
evaluation is a strict isomorphism, not merely a homotopy equivalence. -/
theorem last_eval (n : ℕ) {E : BisimplicialSet.{0}} (p : E ⟶ QFT.X n) : IsIso (QFQ.ev p (last n)) :=
  eval_iso p (last n) (last_chart n)
#print axioms last_chart
#print axioms inc_iso
#print axioms eval_iso
#print axioms last_eval
end
end QFW
