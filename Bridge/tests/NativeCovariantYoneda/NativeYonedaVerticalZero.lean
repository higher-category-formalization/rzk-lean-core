import NativeYonedaColumns
open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
theorem fatPoint_iso : IsIso (η.app pt.{u}) := by
  have ht : IsIso (SSet.stdSimplex.isTerminalObj₀.from pt.{u}) := by
    have e : SSet.stdSimplex.isTerminalObj₀.from pt.{u} = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [e]; infer_instance
  have hc : IsIso (pointFatJoinCylinder pt.{u}) := by unfold pointFatJoinCylinder; infer_instance
  have hp : IsIso (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) pt) :=
    (BinaryFan.isLimit_iff_isIso_fst SSet.stdSimplex.isTerminalObj₀ (BinaryFan.mk _ _)).1
      ⟨CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _⟩
  have hk : IsIso (cylinderToPrefixPointJoin.{u} 0 ≫ (simplicialJoinStdIso 0 0).hom) := by
    rw [cylinderToPrefixPointJoin_zero_comp_std]; exact hp
  have hs : IsIso (cylinderToPrefixJoin pt.{u}) := by
    rw [show pt.{u} = (Δ[0] : SSet.{u}) from rfl, cylinderToPrefixJoin_stdSimplex]
    exact IsIso.of_isIso_comp_right (cylinderToPrefixPointJoin 0) (simplicialJoinStdIso 0 0).hom
  have hcomp : IsIso (pointFatJoinCylinder pt.{u} ≫ pointFatJoinComparison pt) := by
    rw [pointFatJoinComparison_onCylinder]; exact hs
  have hr : IsIso ((η.app pt.{u}).right) :=
    IsIso.of_isIso_comp_left (pointFatJoinCylinder pt) (pointFatJoinComparison pt)
  let : IsIso ((Under.forget _).map (η.app pt.{u})) := hr
  exact isIso_of_reflects_iso (η.app pt) (Under.forget _)
/-- At degree zero, maps out of the ordinary and fat join give the same
vertices, for every pointed simplicial set, without fibrancy. -/
theorem cmp_vertex_bijective (P : Under pt.{u}) : Function.Bijective ((cmp.app P).app (op ⦋0⦌)) := by
  constructor
  · exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (mono_cmp P) _)
  · intro y
    let : IsIso (η.app pt.{u}) := fatPoint_iso
    let f : pt ⟶ H.obj P := SSet.yonedaEquiv.symm y
    let b := (fat.homEquiv pt P).symm f
    let k := (ord.homEquiv pt P) (inv (η.app pt) ≫ b)
    have hk : k ≫ cmp.app P = f := by
      apply (fat.homEquiv pt P).symm.injective
      rw [underlying]
      dsimp only [k]
      rw [Equiv.symm_apply_apply, IsIso.hom_inv_id_assoc]
    refine ⟨SSet.yonedaEquiv k, ?_⟩
    rw [← SSet.yonedaEquiv_comp, hk]
    exact Equiv.apply_symm_apply _ _

/-- A genuine isomorphism in the remaining vertical simplicial direction,
not merely a bijection on the underlying points of a Segal space. -/
theorem vertical_zero_iso (X : BisimplicialSet.{u}) (a : Vertex X) :
    IsIso ((compare X a).app (op ⦋0⦌)) := by
  let (d : SimplexCategoryᵒᵖ) : IsIso (((compare X a).app (op ⦋0⦌)).app d) :=
    (isIso_iff_bijective _).2 (cmp_vertex_bijective ((pointedColumns X a).obj d))
  exact NatIso.isIso_of_isIso_app _
end
end NativeYoneda.Pointed
#print axioms NativeYoneda.Pointed.fatPoint_iso
#print axioms NativeYoneda.Pointed.cmp_vertex_bijective
#print axioms NativeYoneda.Pointed.vertical_zero_iso
