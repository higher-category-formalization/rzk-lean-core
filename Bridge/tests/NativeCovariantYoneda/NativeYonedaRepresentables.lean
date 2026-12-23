import NativeYonedaFatLeft
import NativeYonedaArguments

/-! Actual fixed-source natural families H_a → H_b go to the ordered space
of arrows b → a. This identifies both faces in X itself. No functorial
higher-composition structure is asserted. -/
open CategoryTheory Limits Opposite MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Pointed.Representables
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (X : BisimplicialSet.{u}) (b a : Vertex X)
abbrev Fiber := QFN.Fiber (fatProjection X b) a
abbrev proj := pullback.fst (Arguments.tgt X b) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
abbrev ord := QIM.opj X b a
abbrev space := verticalSliceMappingSpace (fatProjection X b) (fatProjection X a)

def forget := proj X b a ≫ Arguments.strip X b

def toOrdered : Fiber X b a ⟶ orderedMappingSpace X b a :=
  pullback.lift (forget X b a) (SSet.stdSimplex.isTerminalObj₀.from _)
    ((QIM.Geometry.match_iff _ X b a _).2 ⟨by
      rw [forget,Category.assoc,Arguments.strip_source,SSet.comp_const],by
      rw [forget,Category.assoc,Arguments.strip_target,pullback.condition,SSet.comp_const]⟩)

theorem faces : ord X b a ≫ X.δ 1 = SSet.const b ∧ ord X b a ≫ X.δ 0 = SSet.const a := by
  apply (QIM.Geometry.match_iff _ X b a _).1
  rw [pullback.condition]; congr 1
  apply SSet.stdSimplex.isTerminalObj₀.hom_ext
def reassemble := ((Arguments.edgeEquiv X b (SSet.const a)).symm ⟨ord X b a,faces X b a⟩).val
theorem reassemble_strip : reassemble X b a ≫ Arguments.strip X b = ord X b a :=
  Arguments.rebuild_strip X b (ord X b a) (faces X b a).1
def fromOrdered : orderedMappingSpace X b a ⟶ Fiber X b a :=
  pullback.lift (reassemble X b a) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    rw [SSet.comp_const]
    exact ((Arguments.edgeEquiv X b (SSet.const a)).symm ⟨ord X b a,faces X b a⟩).property)
theorem to_fst : toOrdered X b a ≫ ord X b a = forget X b a := pullback.lift_fst _ _ _
theorem from_fst : fromOrdered X b a ≫ proj X b a = reassemble X b a := pullback.lift_fst _ _ _

def iso : Fiber X b a ≅ orderedMappingSpace X b a where
  hom := toOrdered X b a
  inv := fromOrdered X b a
  hom_inv_id := by
    apply pullback.hom_ext
    · apply Arguments.strip_cancel X b
      change (((toOrdered X b a ≫ fromOrdered X b a) ≫ proj X b a) ≫ Arguments.strip X b) = _
      rw [Category.assoc (toOrdered X b a) (fromOrdered X b a) (proj X b a),from_fst,Category.assoc,reassemble_strip,to_fst,Category.id_comp]; rfl
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,to_fst,forget,← Category.assoc,from_fst,reassemble_strip,Category.id_comp]
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext

def evaluation : space X b a ⟶ orderedMappingSpace X b a := fatEvaluation (fatProjection X b) a ≫ (iso X b a).hom

theorem rlp (hX : IsCompleteSegalSpaceSpec X) :
    (monomorphisms SSet.{u}).rlp (evaluation X b a) :=
  (monomorphisms SSet).rlp.comp_mem _ _ (FatFibration.representableEvaluation hX a b) (rlp_of_isIso _ (iso X b a).hom)

theorem onEdge : evaluation X b a ≫ ord X b a = fatEvaluation (fatProjection X b) a ≫ forget X b a := by
  rw [evaluation,Category.assoc]; exact congrArg (_ ≫ ·) (to_fst X b a)

open CartesianMonoidalCategory
def identityFamily : pt ⟶ space X a a :=
  (verticalSliceMappingSpaceHomEquiv (fatProjection X a) (fatProjection X a) pt).symm ⟨fst _ _,rfl⟩

theorem evaluate_identity : (identityFamily X a ≫ evaluation X a a) ≫ ord X a a =
    (SSet.const a : pt ⟶ _) ≫ X.σ 0 := by
  rw [Category.assoc,onEdge,forget,← Category.assoc,← Category.assoc,← fatRead]
  rw [identityFamily,Equiv.apply_symm_apply,fatIn,lift_fst,NatTrans.comp_app]
  change _ ≫ (fatMarkMap X a).app (op ⦋0⦌) ≫ Arguments.strip X a = _
  rw [show (vertexObjectIsTerminal.from (verticalParameter pt)).app (op ⦋0⦌) =
      verticalPointIso.hom from (SSet.stdSimplex.isTerminalObj₀.ofIso verticalPointIso).hom_ext _ _]
  rw [← Category.assoc]; exact Arguments.read_mark X a

/-- The reversed claim is genuinely false: on the walking arrow there
is no natural family H_0 → H_1, since its identity value would be 1 → 0. -/
theorem no_reverse (f : pt.{0} ⟶ space QIN.Walking.W (QIN.Walking.v 1) (QIN.Walking.v 0)) : False := by
  let W := QIN.Walking.W
  let v := QIN.Walking.v
  let h := f ≫ evaluation W (v 1) (v 0)
  let t := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let s := orderedMappingSpaceObjEquiv W (v 1) (v 0) (op ⦋0⦌) t (h.app _ t)
  have l : SSet.stdSimplex.asOrderHom s.val 0 = 1 := congrArg SSet.stdSimplex.obj₀Equiv s.property.1
  have r : SSet.stdSimplex.asOrderHom s.val 1 = 0 := congrArg SSet.stdSimplex.obj₀Equiv s.property.2
  have q := (SSet.stdSimplex.asOrderHom s.val).monotone (show (0 : Fin 2) ≤ 1 by decide)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (by simpa only [l,r] using q)
end
end NativeYoneda.Pointed.Representables
#print axioms NativeYoneda.Pointed.Representables.iso
#print axioms NativeYoneda.Pointed.Representables.rlp
#print axioms NativeYoneda.Pointed.Representables.evaluate_identity
#print axioms NativeYoneda.Pointed.Representables.no_reverse
