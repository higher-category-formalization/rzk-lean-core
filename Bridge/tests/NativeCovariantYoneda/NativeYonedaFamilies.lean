import NativeYonedaAmbient

/-! Functor-of-points presentation of a dependent family on actual source-anchored
arrows in the native model. The family law uses all bisimplicial probes, not
merely an assignment on global vertices or a collection of pointwise functions. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace NativeYoneda.Pointed.Families
open Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X E : BisimplicialSet.{u}} (a : Vertex X) (V : BisimplicialSet.{u}) (p : E ⟶ X)
/-- Arguments at an arbitrary test space. The target and both literal endpoints
are recorded, even though the target can be read off the second endpoint. -/
@[ext] structure Arg (T : BisimplicialSet.{u}) where
  b : T ⟶ X
  g : T ⟶ pow X
  source_eq : g ≫ endpoint X 0 = constantMap X a T
  target_eq : g ≫ endpoint X 1 = b
  k : T ⟶ V

variable {a V}
def Arg.pre {T S : BisimplicialSet.{u}} (A : Arg a V S) (r : T ⟶ S) : Arg a V T where
  b := r ≫ A.b
  g := r ≫ A.g
  source_eq := by rw [Category.assoc,A.source_eq,comp_constant]
  target_eq := by rw [Category.assoc,A.target_eq]
  k := r ≫ A.k

variable (a V)
/-- The sections at all arguments must commute with every change of test. -/
structure Family where
  val {T : BisimplicialSet.{u}} (A : Arg a V T) : T ⟶ E
  over {T : BisimplicialSet.{u}} (A : Arg a V T) : val A ≫ p = A.b
  natural {S T : BisimplicialSet.{u}} (A : Arg a V S) (r : T ⟶ S) : val (A.pre r) = r ≫ val A

abbrev U := obj X a ⊗ V
abbrev base : U a V ⟶ X := fst _ _ ≫ fatProjection X a
def sample : Arg a V (U a V) where
  b := base a V
  g := fst _ _ ≫ intoPower X a
  source_eq := by rw [Category.assoc,source,comp_constant]
  target_eq := by rw [Category.assoc,Ambient.target]
  k := snd _ _

variable {a V}
def classify {T : BisimplicialSet.{u}} (A : Arg a V T) : T ⟶ U a V :=
  lift (overPower X a A.g A.source_eq) A.k
theorem classify_source {T} (A : Arg a V T) :
    classify A ≫ (sample a V).g = A.g := by
  change classify A ≫ fst _ _ ≫ intoPower X a = _
  rw [← Category.assoc]; simp only [classify,lift_fst,overPower_realizes]
theorem classify_base {T} (A : Arg a V T) :
    classify A ≫ base a V = A.b := by
  change classify A ≫ fst _ _ ≫ fatProjection X a = _
  rw [← Ambient.target X a, ← Category.assoc (fst (obj X a) V), ← Category.assoc]
  exact (congrArg (· ≫ endpoint X 1) (classify_source A)).trans A.target_eq

theorem classify_unique {T} (A : Arg a V T) (r : T ⟶ U a V)
    (hg : r ≫ (sample a V).g = A.g) (hk : r ≫ (sample a V).k = A.k) : r = classify A := by
  let : Mono (intoPower X a) := intoPower_mono X a
  apply CartesianMonoidalCategory.hom_ext
  · apply (cancel_mono (intoPower X a)).1
    simpa only [classify,lift_fst,overPower_realizes,Category.assoc,sample] using hg
  · simpa only [classify,lift_snd,sample] using hk

theorem classify_pre {T S} (A : Arg a V S) (r : T ⟶ S) :
    classify (A.pre r) = r ≫ classify A := by
  symm; apply classify_unique
  · rw [Category.assoc,classify_source]; rfl
  · change (r ≫ classify A) ≫ snd _ _ = r ≫ A.k
    rw [Category.assoc]; simp only [classify,lift_snd]

theorem sample_classify : classify (sample a V) = 𝟙 (U a V) := by
  symm; apply classify_unique <;> simp only [Category.id_comp]
theorem sample_pre {T} (A : Arg a V T) : (sample a V).pre (classify A) = A := by
  apply Arg.ext
  · exact classify_base A
  · exact classify_source A
  · exact lift_snd _ _

variable (a V)
abbrev Sections := {s : U a V ⟶ E // s ≫ p = base a V}

def ofSection (s : Sections a V p) : Family a V p where
  val A := classify A ≫ s.val
  over A := by rw [Category.assoc,s.property,classify_base]
  natural A r := by rw [classify_pre,Category.assoc]

def toSection (F : Family a V p) : Sections a V p :=
  ⟨F.val (sample a V), F.over _⟩

theorem ofSection_apply (F : Family a V p) {T} (A : Arg a V T) :
    (ofSection a V p (toSection a V p F)).val A = F.val A := by
  change classify A ≫ F.val (sample a V) = _
  rw [← F.natural, sample_pre]

theorem family_ext (F G : Family a V p) (h : ∀ (T) (A : Arg a V T), F.val A = G.val A) : F = G := by
  cases F with
  | mk f fo fn =>
    cases G with
    | mk g go gn =>
      have hv : @f = @g := by funext T A; exact h T A
      cases hv; rfl

def familyEquiv : Family a V p ≃ Sections a V p where
  toFun := toSection a V p
  invFun := ofSection a V p
  left_inv F := by
    apply family_ext a V p
    intro T A; exact ofSection_apply a V p F A
  right_inv s := by
    apply Subtype.ext
    change classify (sample a V) ≫ s.val = s.val
    rw [sample_classify,Category.id_comp]

/-- This identifies the already tested mapping space with natural dependent
assignments on the actual ambient target and ordered arrows, for every
vertical parameter. It is not a completeness/soundness theorem for syntax. -/
def mappingFamilies (K : SSet.{u}) :
    (K ⟶ verticalSliceMappingSpace p (fatProjection X a)) ≃ Family a (verticalParameter K) p :=
  (verticalSliceMappingSpaceHomEquiv p (fatProjection X a) K).trans (familyEquiv a _ p).symm

/-- The actual identity vertex becomes the constant *entire* cylinder after
embedding into the ambient exponential. -/
def constantArrow : vertexObject ⟶ pow X := MonoidalClosed.curry (constantMap X a (J ⊗ vertexObject))
theorem identity_arrow : fatMarkMap X a ≫ intoPower X a = constantArrow a := by
  let c := constantMap X a (J ⊗ vertexObject)
  have h : entry vertexObject 0 ≫ c = constantMap X a vertexObject := comp_constant X a _
  have w : fatMarkMap X a = globalWrap X a c h := by
    apply (vertexMapEquiv _).injective
    rw [fatMarkMap, Equiv.apply_symm_apply, vertexMapEquiv_eq_app _ _ (SSet.yonedaEquiv (𝟙 pt))]
    let m := markedFat ((pointedColumns X a).obj (op ⦋0⦌))
    change SSet.yonedaEquiv m = (packCol X a c h (op ⦋0⦌)).app _ (SSet.yonedaEquiv (𝟙 pt))
    rw [← SSet.yonedaEquiv_comp,Category.id_comp]
    rfl
  rw [w]
  change globalWrap X a c h ≫ intoPower X a = MonoidalClosed.curry c
  apply ((ihom.adjunction J).homEquiv _ _).symm.injective
  change MonoidalClosed.uncurry (_ ≫ MonoidalClosed.curry _) = MonoidalClosed.uncurry (MonoidalClosed.curry c)
  rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_curry,MonoidalClosed.uncurry_curry]
  exact globalWrap_uncurry X a _ _

/-- The value of this natural assignment on the actual horizontal identity
of a, at arbitrary vertical K, is the first leg of the named evaluation. -/
def identityArg (K : SSet.{u}) : Arg a (verticalParameter K) (verticalParameter K) :=
  (sample a (verticalParameter K)).pre (fatIn X a K)

theorem identityArg_arrow (K : SSet.{u}) :
    (identityArg a K).g = vertexObjectIsTerminal.from _ ≫ constantArrow a := by
  change lift _ _ ≫ fst _ _ ≫ intoPower X a = _
  rw [← Category.assoc,lift_fst,Category.assoc,identity_arrow]

theorem mappingFamilies_identity (K : SSet.{u})
    (φ : K ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    (((mappingFamilies a p K) φ).val (identityArg a K)).app (op ⦋0⦌) =
      (φ ≫ fatEvaluation p a) ≫ pullback.fst _ _ := by
  change (classify ((sample a (verticalParameter K)).pre (fatIn X a K)) ≫
    ((verticalSliceMappingSpaceHomEquiv p _ K) φ).val).app _ = _
  rw [classify_pre,sample_classify,Category.comp_id]
  exact fatRead p a φ

theorem identityArg_base (K : SSet.{u}) :
    (identityArg a K).b = constantMap X a (verticalParameter K) := by
  rw [← (identityArg a K).target_eq,identityArg_arrow,Category.assoc,constantArrow,
    curry_endpoint,comp_constant,comp_constant]

/-- A definition in the *strict* fiber from the value of the actual family;
not a postulated equivalence or a choice of a lift. -/
def evaluateFamily (K : SSet.{u}) (F : Family a (verticalParameter K) p) : K ⟶ QFN.Fiber p a := by
  let A := identityArg a K
  let z := (F.val A).app (op ⦋0⦌)
  have hv : z ≫ p.app (op ⦋0⦌) = (SSet.const a : K ⟶ _) := by
    have h := NatTrans.congr_app (F.over A) (op ⦋0⦌)
    change z ≫ p.app _ = ((fatIn X a K) ≫ fst _ _ ≫ fatProjection X a).app (op ⦋0⦌) at h
    rw [← Category.assoc,lift_fst] at h
    change z ≫ p.app _ = (vertexObjectIsTerminal.from _ ≫ fatMarkMap X a).app _ ≫ (fatProjection X a).app _ at h
    rw [Arguments.mark_coordinate] at h
    exact h.trans (Arguments.idArg X a K).property
  exact pullback.lift z (SSet.stdSimplex.isTerminalObj₀.from K) (hv.trans (SSet.comp_const _ _).symm)

theorem mappingFamilies_evaluation (K : SSet.{u}) (φ : K ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    evaluateFamily a p K (mappingFamilies a p K φ) = φ ≫ fatEvaluation p a := by
  apply pullback.hom_ext
  · rw [evaluateFamily,pullback.lift_fst]; exact mappingFamilies_identity _ _ _ _
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end
end NativeYoneda.Pointed.Families
#print axioms NativeYoneda.Pointed.Families.classify_unique
#print axioms NativeYoneda.Pointed.Families.familyEquiv
#print axioms NativeYoneda.Pointed.Families.mappingFamilies

#print axioms NativeYoneda.Pointed.Families.identity_arrow
#print axioms NativeYoneda.Pointed.Families.mappingFamilies_identity

#print axioms NativeYoneda.Pointed.Families.mappingFamilies_evaluation
