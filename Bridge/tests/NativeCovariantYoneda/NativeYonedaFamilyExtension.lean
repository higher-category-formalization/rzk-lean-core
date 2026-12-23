import NativeYonedaFamilies

/-! Relative choice of an actual natural dependent family along *every* vertical
cofibration, expressed without giving a map into the chosen representing object
as input. All constructions are in the native geometric model. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace NativeYoneda.Pointed.Families
open Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E : BisimplicialSet.{u}} {a : Vertex X} {V W T : BisimplicialSet.{u}} {p : E ⟶ X}

def Arg.post (A : Arg a V T) (v : V ⟶ W) : Arg a W T :=
  { b := A.b, g := A.g, source_eq := A.source_eq, target_eq := A.target_eq, k := A.k ≫ v }

theorem Arg.post_pre {S} (A : Arg a V T) (r : S ⟶ T) (v : V ⟶ W) : (A.pre r).post v = (A.post v).pre r := by
  apply Arg.ext
  · rfl
  · rfl
  · exact Category.assoc _ _ _

def reparam (F : Family a W p) (v : V ⟶ W) : Family a V p where
  val A := F.val (A.post v)
  over A := F.over (A.post v)
  natural A r := by rw [Arg.post_pre,F.natural]

theorem classify_post (A : Arg a V T) (v : V ⟶ W) :
    classify (A.post v) = classify A ≫ obj X a ◁ v := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc,whiskerLeft_fst,classify,lift_fst,Arg.post]
  · rw [Category.assoc,whiskerLeft_snd,← Category.assoc]
    simp only [classify,lift_snd,Arg.post]

private theorem vertical_restrict {A : BisimplicialSet.{u}} (q : A ⟶ X) {K L : SSet.{u}}
    (r : K ⟶ L) (φ : L ⟶ verticalSliceMappingSpace p q) :
    ((verticalSliceMappingSpaceHomEquiv p q K) (r ≫ φ)).val =
      (A ◁ QFM.vreindex r) ≫ ((verticalSliceMappingSpaceHomEquiv p q L) φ).val := by
  let Z := (ihom A).obj E
  let f := φ ≫ pullback.fst _ _
  let g := (verticalParameterHomEquiv L Z).symm f
  have n : (verticalParameterHomEquiv K Z).symm (r ≫ f) = QFM.vreindex r ≫ g := by
    apply (verticalParameterHomEquiv K Z).injective
    rw [Equiv.apply_symm_apply]
    change r ≫ f = r ≫ g.app (op ⦋0⦌)
    rw [show g.app (op ⦋0⦌) = f from (verticalParameterHomEquiv L Z).apply_symm_apply f]
  change uncurry ((verticalParameterHomEquiv K Z).symm ((r ≫ φ) ≫ pullback.fst _ _)) = _ ≫ uncurry g
  rw [Category.assoc]; change uncurry ((verticalParameterHomEquiv K Z).symm (r ≫ f)) = _
  rw [n,uncurry_natural_left]

theorem mappingFamilies_natural {K L : SSet.{u}} (r : K ⟶ L)
    (φ : L ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    mappingFamilies a p K (r ≫ φ) = reparam (mappingFamilies a p L φ) (QFM.vreindex r) := by
  apply family_ext
  intro T A
  change classify A ≫ ((verticalSliceMappingSpaceHomEquiv p _ K) (r ≫ φ)).val =
    classify (A.post _) ≫ ((verticalSliceMappingSpaceHomEquiv p _ L) φ).val
  rw [vertical_restrict,classify_post,Category.assoc]

theorem evaluateFamily_natural {K L : SSet.{u}} (r : K ⟶ L) (F : Family a (verticalParameter L) p) :
    evaluateFamily a p K (reparam F (QFM.vreindex r)) = r ≫ evaluateFamily a p L F := by
  obtain ⟨φ,rfl⟩ := (mappingFamilies a p L).surjective F
  rw [← mappingFamilies_natural,mappingFamilies_evaluation,mappingFamilies_evaluation,Category.assoc]

/-- Native dependent Yoneda extension: a coherent family given over K and a
specified value on the literal identity over L extend together, with *strict*
matching on the given K. No choice of source proof/interpreter is assumed. -/
theorem relative_extension (hX : IsCompleteSegalSpaceSpec X) (hp : IsReedyLeftFibration p)
    {K L : SSet.{u}} (r : K ⟶ L) [Mono r] (F : Family a (verticalParameter K) p)
    (y : L ⟶ QFN.Fiber p a) (hy : evaluateFamily a p K F = r ≫ y) :
    ∃ G : Family a (verticalParameter L) p, reparam G (QFM.vreindex r) = F ∧
      evaluateFamily a p L G = y := by
  let φ := (mappingFamilies a p K).symm F
  have hφ : mappingFamilies a p K φ = F := Equiv.apply_symm_apply _ _
  have sq : CommSq φ r (fatEvaluation p a) y :=
    ⟨(mappingFamilies_evaluation a p K φ).symm.trans ((congrArg (evaluateFamily a p K) hφ).trans hy)⟩
  let := fatEvaluation_rlp hX p hp a r (inferInstance : Mono r)
  let G := mappingFamilies a p L sq.lift
  refine ⟨G,?_,(mappingFamilies_evaluation a p L sq.lift).trans sq.fac_right⟩
  change reparam (mappingFamilies a p L sq.lift) _ = _
  rw [← mappingFamilies_natural,sq.fac_left,hφ]

end
end NativeYoneda.Pointed.Families
#print axioms NativeYoneda.Pointed.Families.mappingFamilies_natural
#print axioms NativeYoneda.Pointed.Families.evaluateFamily_natural
#print axioms NativeYoneda.Pointed.Families.relative_extension
