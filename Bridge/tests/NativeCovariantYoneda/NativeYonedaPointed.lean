import NativeYoneda
import LeanFormalizations.Quasicategories.PointFatJoinConnectedColimits
import Mathlib.CategoryTheory.Adjunction.Mates

/-! The actual point-preserving comparison of the ordinary- and fat-join
representables, compatible with pointed changes of columns. -/
open CategoryTheory Limits Opposite MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev pt : SSet.{u} := Δ[0]
abbrev ord := simplicialJoinUnderLeftAdjunction pt.{u}
abbrev fat := pointFatJoinUnderAdjunction.{u}
abbrev η := pointFatJoinComparisonUnderNatTrans.{u}
abbrev U := joinExtensionsArrow pt.{u} ⋙ Arrow.leftFunc
abbrev H := fixedSourceArrowsFunctor.{u}

/-- This is the mate of the pre-existing fat-to-ordinary point join under its apex. -/
def cmp : U.{u} ⟶ H.{u} := conjugateEquiv ord fat η

theorem underlying {T : SSet.{u}} {P : Under pt.{u}} (k : T ⟶ U.obj P) :
    (fat.homEquiv T P).symm (k ≫ cmp.app P) =
      η.app T ≫ (ord.homEquiv T P).symm k := by
  rw [Adjunction.homEquiv_symm_apply,Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc]
  have m := conjugateEquiv_counit ord fat η P
  change pointFatJoinUnderLeft.map k ≫ (pointFatJoinUnderLeft.map (cmp.app P) ≫ fat.counit.app P) =
    η.app T ≫ (simplicialJoinUnderLeft pt).map k ≫ ord.counit.app P
  change pointFatJoinUnderLeft.map (cmp.app P) ≫ fat.counit.app P = _ at m
  rw [m,← Category.assoc,η.naturality]
  exact Category.assoc _ _ _

/-- On *any* test simplicial set, read the cylinder by precomposing the actual
join extension with the natural quotient/collapse. -/
theorem cylinder {T : SSet.{u}} {P : Under pt.{u}} (k : T ⟶ U.obj P) :
    (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv P.hom) (k ≫ cmp.app P)).val =
      cylinderToPrefixJoin T ≫ ((ord.homEquiv T P).symm k).right := by
  let F := (fat.homEquiv T P).symm (k ≫ cmp.app P)
  have h := pointFatJoinUnderHomEquiv_onCylinder F
  have hF : pointFatJoinUnderHomEquiv T P F = k ≫ cmp.app P := by
    rw [← pointFatJoinUnderAdjunction_homEquiv]; exact Equiv.apply_symm_apply _ _
  rw [hF] at h
  rw [h]
  dsimp only [F]
  rw [underlying, Under.comp_right,← Category.assoc]
  exact congrArg (· ≫ ((ord.homEquiv T P).symm k).right) (pointFatJoinComparison_onCylinder T)

/-- The comparison lies strictly over the projection to the moving target. -/
theorem target_onTest {T : SSet.{u}} {P : Under pt.{u}} (k : T ⟶ U.obj P) :
    (k ≫ cmp.app P) ≫ fixedSourceArrowsTarget (SSet.yonedaEquiv P.hom) =
      k ≫ joinExtensionsProjection P.hom := by
  rw [← fixedSourceArrowsHomEquiv_target, cylinder, ← Category.assoc,
    leftCylinderEndpoint_one_cylinderToPrefixJoin]
  have h := simplicialJoinUnderLeft_homEquiv_projection ((ord.homEquiv T P).symm k)
  change (ord.homEquiv T P) ((ord.homEquiv T P).symm k) ≫ _ = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm
theorem target (P : Under pt.{u}) :
    cmp.app P ≫ fixedSourceArrowsTarget (SSet.yonedaEquiv P.hom) =
      joinExtensionsProjection P.hom := by
  simpa only [Category.id_comp] using target_onTest (P := P) (𝟙 _)

theorem fat_target_natural {P Q : Under pt.{u}} (g : P ⟶ Q) :
    H.map g ≫ fixedSourceArrowsTarget (SSet.yonedaEquiv Q.hom) =
      fixedSourceArrowsTarget (SSet.yonedaEquiv P.hom) ≫ g.right := by
  have h := fixedSourceArrowsMap_onCylinder g (𝟙 (H.obj P))
  rw [Category.id_comp] at h
  change fixedSourceArrowsMap g ≫ _ = _
  rw [← fixedSourceArrowsHomEquiv_target, h, ← Category.assoc, fixedSourceArrowsHomEquiv_target,
    Category.id_comp]

def fatRepresentable (X : BisimplicialSet.{u}) (a : Vertex X) : BisimplicialSet.{u} :=
  transposeSimplicialSpace (pointedColumns X a ⋙ H)
def fatProjection (X : BisimplicialSet.{u}) (a : Vertex X) : fatRepresentable X a ⟶ X :=
  horizontalColumnFunctors.flip.map
    ({ app := fun d => fixedSourceArrowsTarget (SSet.yonedaEquiv (((pointedColumns X a).obj d).hom))
       naturality := fun _ _ θ => fat_target_natural ((pointedColumns X a).map θ) } :
       pointedColumns X a ⋙ H ⟶ transposeSimplicialSpace X)
def compare (X : BisimplicialSet.{u}) (a : Vertex X) : covariantRepresentable X a ⟶ fatRepresentable X a :=
  horizontalColumnFunctors.flip.map (Functor.whiskerLeft (pointedColumns X a) cmp)
theorem compare_over (X : BisimplicialSet.{u}) (a : Vertex X) :
    compare X a ≫ fatProjection X a = covariantRepresentableProjection X a := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d
  exact NatTrans.congr_app (target ((pointedColumns X a).obj d)) n

/-- The constant cylinder is specified without using the comparison map. -/
def markedFat (P : Under pt.{u}) : pt ⟶ H.obj P :=
  (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv P.hom)).symm
    ⟨SSet.const (SSet.yonedaEquiv P.hom), SSet.comp_const _ _⟩
abbrev atPoint {C : SSet.{u}} (x : C _⦋0⦌) : Under pt.{u} :=
  Under.mk (SSet.const x : pt ⟶ C)
def constantJoin {C : SSet.{u}} (x : C _⦋0⦌) :
    (simplicialJoinUnderLeft pt).obj pt ⟶ atPoint x :=
  Under.homMk (SSet.const x) (SSet.comp_const _ _)

theorem ordinary_mark (C : SSet.{u}) (x : C _⦋0⦌) :
    SSet.yonedaEquiv (ord.homEquiv pt (atPoint x) (constantJoin x)) =
      pointUndercategoryIdentity x := by
  apply Under.UnderMorphism.ext
  change ((ord.homEquiv pt (atPoint x) (constantJoin x)).app _ _).right = SSet.const x
  rw [simplicialJoinUnderLeft_homEquiv_app_right]
  exact SSet.comp_const _ _

theorem compare_mark (C : SSet.{u}) (x : C _⦋0⦌) :
    (cmp.app (atPoint x)).app (op ⦋0⦌) (pointUndercategoryIdentity x) =
      SSet.yonedaEquiv (markedFat (atPoint x)) := by
  rw [← ordinary_mark C x, ← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  apply (fixedSourceArrowsHomEquiv _).injective
  apply Subtype.ext
  rw [cylinder, Equiv.symm_apply_apply]
  change cylinderToPrefixJoin _ ≫ SSet.const x =
    ((fixedSourceArrowsHomEquiv _) ((fixedSourceArrowsHomEquiv _).symm _)).val
  rw [Equiv.apply_symm_apply, SSet.comp_const]
  exact congrArg (fun v => (SSet.const v : _ ⟶ C)) (SSet.yonedaEquiv_const x).symm

def fatIdentity (X : BisimplicialSet.{u}) (a : Vertex X) : Vertex (fatRepresentable X a) := by
  change (H.obj ((pointedColumns X a).obj (op ⦋0⦌))) _⦋0⦌
  exact SSet.yonedaEquiv (markedFat ((pointedColumns X a).obj (op ⦋0⦌)))

theorem compare_identity (X : BisimplicialSet.{u}) (a : Vertex X) :
    ((compare X a).app (op ⦋0⦌)).app (op ⦋0⦌) (covariantRepresentableIdentity X a) =
      fatIdentity X a :=
  compare_mark (horizontalColumn X (op ⦋0⦌)) (vertexInColumn X a (op ⦋0⦌))

def fatMarkMap (X : BisimplicialSet.{u}) (a : Vertex X) : vertexObject ⟶ fatRepresentable X a :=
  (vertexMapEquiv _).symm (fatIdentity X a)
theorem compare_marked (X : BisimplicialSet.{u}) (a : Vertex X) :
    covariantRepresentableIdentityMap X a ≫ compare X a = fatMarkMap X a := by
  apply (vertexMapEquiv _).injective
  let t : Vertex vertexObject.{u} := SSet.stdSimplex.obj₀Equiv.symm 0
  rw [vertexMapEquiv_eq_app _ _ t]
  change (((compare X a).app (op ⦋0⦌)).app (op ⦋0⦌))
    ((((covariantRepresentableIdentityMap X a).app (op ⦋0⦌)).app (op ⦋0⦌)) t) = _
  rw [← vertexMapEquiv_eq_app, covariantRepresentableIdentityMap, Equiv.apply_symm_apply,
    fatMarkMap, Equiv.apply_symm_apply, compare_identity]
theorem fat_mark_projection (X : BisimplicialSet.{u}) (a : Vertex X) :
    verticalPoint (fatMarkMap X a ≫ fatProjection X a) = SSet.const a := by
  rw [← compare_marked,Category.assoc, compare_over, covariantRepresentableIdentityMap_projection]

open CartesianMonoidalCategory
abbrev fatIn (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) :=
  lift (vertexObjectIsTerminal.from (verticalParameter K) ≫ fatMarkMap X a) (𝟙 (verticalParameter K))

/-- Precomposition on simplicial families of *actual maps over X*. -/
def restrictAt {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (φ : K ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    K ⟶ verticalSliceMappingSpace p (covariantRepresentableProjection X a) :=
  (verticalSliceMappingSpaceHomEquiv p _ K).symm ⟨(compare X a ▷ verticalParameter K) ≫
    ((verticalSliceMappingSpaceHomEquiv p _ K) φ).val, by
      rw [Category.assoc, ((verticalSliceMappingSpaceHomEquiv p _ K) φ).property,
        ← Category.assoc, whiskerRight_fst, Category.assoc, compare_over]⟩
theorem restrictAt_read {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (φ : K ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    QFL.unc (p:=p) (a:=a) (restrictAt p a φ) =
      (compare X a ▷ verticalParameter K) ≫ ((verticalSliceMappingSpaceHomEquiv p _ K) φ).val := by
  change ((verticalSliceMappingSpaceHomEquiv p _ K) ((verticalSliceMappingSpaceHomEquiv p _ K).symm _)).val = _
  rw [Equiv.apply_symm_apply]

/-- For every vertical simplicial parameter, restriction of the fixed-source
family along its *independently specified constant cylinder* gives exactly
the actual ordinary Yoneda evaluation after the change of representables. -/
theorem evaluation_onTest {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (φ : K ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    (fatIn X a K ≫ ((verticalSliceMappingSpaceHomEquiv p _ K) φ).val).app (op ⦋0⦌) =
      (restrictAt p a φ ≫ covariantYonedaEvaluation p a) ≫ pullback.fst _ _ := by
  rw [← QIO.atIdentity, restrictAt_read]
  change _ = ((QFK.inc X a K ≫ (compare X a ▷ verticalParameter K)) ≫
    ((verticalSliceMappingSpaceHomEquiv p _ K) φ).val).app (op ⦋0⦌)
  rw [QFK.inc, lift_whiskerRight, Category.assoc, compare_marked]

open MonoidalClosed
private theorem vpost {T U : BisimplicialSet.{u}} {K : SSet.{u}} (g : verticalParameter K ⟶ T) (f : T ⟶ U) :
    verticalParameterHomEquiv K U (g ≫ f) = verticalParameterHomEquiv K T g ≫ f.app (op ⦋0⦌) :=
  verticallyDiscreteAdjRowZero.homEquiv_naturality_right (horizontalColumnFunctors.flip.map g) (horizontalColumnFunctors.flip.map f)

private theorem specializeFamily {A E : BisimplicialSet.{u}} (K : SSet.{u}) (i : vertexObject ⟶ A)
    (g : K ⟶ verticalMappingObject A E) :
    verticalParameterHomEquiv K E
      (CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from (verticalParameter K) ≫ i)
        (𝟙 (verticalParameter K)) ≫ verticalMappingFamilyEquiv A E K g) =
        g ≫ (evaluationAtPoint i E).app (op ⦋0⦌) := by
  let T := verticalParameter K
  let f := (verticalParameterHomEquiv K ((ihom A).obj E)).symm g
  change verticalParameterHomEquiv K E (CartesianMonoidalCategory.lift _ (𝟙 T) ≫ uncurry f) = _
  have h : CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from T ≫ i) (𝟙 T) ≫ uncurry f =
      f ≫ evaluationAtPoint i E := by
    rw [uncurry_eq,evaluationAtPoint,← Category.assoc,← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,CartesianMonoidalCategory.lift_fst]
      simp [← Category.assoc,vertexObjectIsTerminal.hom_ext (f ≫ vertexObjectIsTerminal.from _) (vertexObjectIsTerminal.from T)]
    · simp
  rw [h,vpost,Equiv.apply_symm_apply]



private theorem familyPre {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (q : A ⟶ X)
    {K L : SSet.{u}} (r : K ⟶ L) (φ : L ⟶ verticalSliceMappingSpace p q) :
    ((verticalSliceMappingSpaceHomEquiv p q K) (r ≫ φ)).val =
      (A ◁ QFM.vreindex r) ≫ ((verticalSliceMappingSpaceHomEquiv p q L) φ).val := by
  let Z := (ihom A).obj E
  let f := φ ≫ pullback.fst _ _
  let g := (verticalParameterHomEquiv L Z).symm f
  have nat : (verticalParameterHomEquiv K Z).symm (r ≫ f) = QFM.vreindex r ≫ g := by
    apply (verticalParameterHomEquiv K Z).injective
    rw [Equiv.apply_symm_apply]
    change r ≫ f = r ≫ g.app (op ⦋0⦌)
    rw [show g.app (op ⦋0⦌) = f from (verticalParameterHomEquiv L Z).apply_symm_apply f]
  change uncurry ((verticalParameterHomEquiv K Z).symm ((r ≫ φ) ≫ pullback.fst _ _)) = _ ≫ uncurry g
  rw [Category.assoc]; change uncurry ((verticalParameterHomEquiv K Z).symm (r ≫ f)) = _
  rw [nat,uncurry_natural_left]

theorem restrictAt_natural {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}}
    (r : K ⟶ L) (φ : L ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    restrictAt p a (r ≫ φ) = r ≫ restrictAt p a φ := by
  apply (verticalSliceMappingSpaceHomEquiv p _ K).injective
  apply Subtype.ext
  change QFL.unc (p:=p) (a:=a) (restrictAt p a (r ≫ φ)) = _
  rw [restrictAt_read, familyPre, familyPre p (covariantRepresentableProjection X a)]
  change _ = _ ≫ QFL.unc (p:=p) (a:=a) (restrictAt p a φ)
  rw [restrictAt_read,← Category.assoc,← Category.assoc,whisker_exchange]

def restrictMap {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :
    verticalSliceMappingSpace p (fatProjection X a) ⟶
      verticalSliceMappingSpace p (covariantRepresentableProjection X a) := restrictAt p a (𝟙 _)

/-- The fat-side map is defined independently: evaluate at the constant horizontal
cylinder using Shared's slice evaluation, then identify its strict fiber over a. -/
def fatEvaluation {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :
    verticalSliceMappingSpace p (fatProjection X a) ⟶ QFN.Fiber p a :=
  verticalSlicePointEvaluation p (fatProjection X a) (fatMarkMap X a) ≫
    eqToHom (congrArg (fun z : pt ⟶ X.obj (op ⦋0⦌) => pullback (p.app (op ⦋0⦌)) z)
      (fat_mark_projection X a))

private theorem fstCast {E B : SSet.{u}} (p : E ⟶ B) {v w : pt ⟶ B} (h : v = w) :
    eqToHom (congrArg (fun z : pt ⟶ B => pullback p z) h) ≫ pullback.fst p w =
      pullback.fst p v := by cases h; simp

theorem fatRead {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K : SSet.{u}}
    (φ : K ⟶ verticalSliceMappingSpace p (fatProjection X a)) :
    (fatIn X a K ≫ ((verticalSliceMappingSpaceHomEquiv p _ K) φ).val).app (op ⦋0⦌) =
      (φ ≫ fatEvaluation p a) ≫ pullback.fst _ _ := by
  rw [Category.assoc, fatEvaluation, Category.assoc, fstCast _ (fat_mark_projection X a), verticalSlicePointEvaluation,
    pullback.lift_fst, ← Category.assoc]
  exact specializeFamily K (fatMarkMap X a) (φ ≫ pullback.fst _ _)

/-- Equality of two actual maps of simplicial sets into the *same* strict
fiber. This comparison of evaluation functions uses no fibrancy assumptions. -/
theorem evaluation_square {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :
    restrictMap p a ≫ covariantYonedaEvaluation p a = fatEvaluation p a := by
  apply pullback.hom_ext
  · have h := (evaluation_onTest p a (𝟙 _)).symm.trans (fatRead p a (𝟙 _))
    simpa only [Category.id_comp,restrictMap] using h
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end
end NativeYoneda.Pointed

#print axioms NativeYoneda.Pointed.cylinder
#print axioms NativeYoneda.Pointed.compare_over
#print axioms NativeYoneda.Pointed.compare_marked
#print axioms NativeYoneda.Pointed.evaluation_onTest
#print axioms NativeYoneda.Pointed.evaluation_square
#print axioms NativeYoneda.Pointed.restrictAt_natural
