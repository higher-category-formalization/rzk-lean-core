import NativeYonedaFamilyExtension
/-! Change of the entire pointed bisimplicial base and cartesian transport of
the coefficient, not merely reindexing a vertical parameter inside a fixed base.
The resulting family literally commutes with application at the horizontal
identity at every test K; no completeness assumption is needed for this square. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Pointed.BaseChange
open Ambient Families
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Y E T V : BisimplicialSet.{u}} (f : X ⟶ Y) (a : Vertex X)
def image : Vertex Y := vertexMapEquiv Y ((vertexMapEquiv X).symm a ≫ f)

theorem image_computation : image f a = (f.app (op ⦋0⦌)).app (op ⦋0⦌) a := by
  let t := SSet.yonedaEquiv (𝟙 pt.{u})
  rw [image,vertexMapEquiv_eq_app _ _ t]
  change ((f.app (op ⦋0⦌)).app (op ⦋0⦌)) (((((vertexMapEquiv X).symm a).app (op ⦋0⦌)).app (op ⦋0⦌)) t) = _
  rw [← vertexMapEquiv_eq_app,Equiv.apply_symm_apply]

theorem constant_post (T : BisimplicialSet.{u}) :
    constantMap X a T ≫ f = constantMap Y (image f a) T := by
  rw [as_vertex,as_vertex,Category.assoc,image,Equiv.symm_apply_apply]

theorem endpoint_post (j : Fin 2) :
    (ihom J).map f ≫ endpoint Y j = endpoint X j ≫ f := by
  rw [← curry_uncurry ((ihom J).map f),curry_endpoint,← Category.id_comp ((ihom J).map f),
    uncurry_natural_right,← Category.assoc]; rfl

def pushArg (A : Arg a V T) : Arg (image f a) V T where
  b := A.b ≫ f
  g := A.g ≫ (ihom J).map f
  source_eq := by rw [Category.assoc,endpoint_post,← Category.assoc,A.source_eq,constant_post]
  target_eq := by rw [Category.assoc,endpoint_post,← Category.assoc,A.target_eq]
  k := A.k

theorem push_pre (A : Arg a V T) {S} (r : S ⟶ T) :
    pushArg f a (A.pre r) = (pushArg f a A).pre r := by
  apply Arg.ext
  · exact Category.assoc _ _ _
  · exact Category.assoc _ _ _
  · rfl

theorem push_identity (K : SSet.{u}) : pushArg f a (identityArg a K) = identityArg (image f a) K := by
  apply Arg.ext
  · change (identityArg a K).b ≫ f = _
    rw [identityArg_base,constant_post,identityArg_base]
  · change (identityArg a K).g ≫ (ihom J).map f = _
    rw [identityArg_arrow,identityArg_arrow,Category.assoc,constantArrow,← curry_natural_right,
      constant_post]; rfl
  · rfl

variable (p : E ⟶ Y)
abbrev pulled := pullback.fst f p

def pullFamily (F : Family (image f a) V p) : Family a V (pulled f p) where
  val A := pullback.lift A.b (F.val (pushArg f a A)) (F.over (pushArg f a A)).symm
  over A := pullback.lift_fst _ _ _
  natural A r := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst,Category.assoc,pullback.lift_fst]; rfl
    · rw [pullback.lift_snd,Category.assoc,pullback.lift_snd,push_pre,F.natural]

/-- Comparison of the point fibers after forgetting the pulled-back base.
The equality below compares actual arrows into the fiber, not just their
homotopy classes. -/
def fiberMap : QFN.Fiber (pulled f p) a ⟶ QFN.Fiber p (image f a) :=
  pullback.lift (pullback.fst _ _ ≫ (pullback.snd f p).app (op ⦋0⦌))
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc,← NatTrans.comp_app,← pullback.condition,NatTrans.comp_app,
        ← Category.assoc,pullback.condition,SSet.comp_const,SSet.comp_const]
      rw [SSet.const_comp,image_computation])

theorem identity_square (K : SSet.{u}) (F : Family (image f a) (verticalParameter K) p) :
    evaluateFamily a (pulled f p) K (pullFamily f a p F) ≫ fiberMap f a p =
      evaluateFamily (image f a) p K F := by
  apply pullback.hom_ext
  · rw [Category.assoc,fiberMap,pullback.lift_fst,← Category.assoc,evaluateFamily,pullback.lift_fst,
      evaluateFamily,pullback.lift_fst]
    have he : (pullFamily f a p F).val (identityArg a K) ≫ pullback.snd f p = F.val (identityArg (image f a) K) := by
      change pullback.lift _ _ _ ≫ pullback.snd f p = _
      rw [pullback.lift_snd,push_identity]
    exact NatTrans.congr_app he (op ⦋0⦌)
  · apply SSet.stdSimplex.isTerminalObj₀.hom_ext

/-- Native named mapping-space evaluation, compared for *every* original
vertical simplex, after an arbitrary change of pointed base. -/
theorem evaluation_square (K : SSet.{u}) (φ : K ⟶ verticalSliceMappingSpace p (fatProjection Y (image f a))) :
    ((mappingFamilies a (pulled f p) K).symm (pullFamily f a p (mappingFamilies (image f a) p K φ)) ≫
        fatEvaluation (pulled f p) a) ≫ fiberMap f a p = φ ≫ fatEvaluation p (image f a) := by
  rw [← mappingFamilies_evaluation,Equiv.apply_symm_apply,identity_square,mappingFamilies_evaluation]
end
end NativeYoneda.Pointed.BaseChange
#print axioms NativeYoneda.Pointed.BaseChange.push_identity
#print axioms NativeYoneda.Pointed.BaseChange.identity_square
#print axioms NativeYoneda.Pointed.BaseChange.evaluation_square
