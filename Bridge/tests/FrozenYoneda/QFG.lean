import QFE
/-!
# A bounded interpretation of the *body* of the frozen C1 Yoneda evaluation
Only the indicated two dependent application binders, exact variable slots, and
the already checked identity fragment.  Does not interpret arbitrary pi-types,
compare compositions, establish covariance, or prove the Yoneda equivalence.
-/
open CategoryTheory Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Simplicial
open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFG
open RzkSource.C1

universe u
set_option backward.isDefEq.respectTransparency false

def cert (l m : Nat) (bad : Bool) := RzkSource.C1.PlainHom.prepend (YonedaEvaluation.validMap l m) (YonedaEvaluation.evaluate l m bad)
theorem accepted (l m : Nat) : (verifyTyping (cert l m false)).isSome = true := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))
theorem rejected (l m : Nat) : (verifyTyping (cert l m true)).isSome = false := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``false))
theorem checked (l m : Nat) :
  CheckedTyping (YonedaEvaluation.withMap l m) (YonedaEvaluation.body l m) (YonedaEvaluation.value l m 1 (YonedaEvaluation.base 0 2)) :=
  verifyTyping_sound (accepted l m)

/-- The type indices fix *both* dependent binder annotations. After z := a
the arrow domain and its codomain both use slot 1, never the old z slot. -/
inductive Spine (l m : Nat) : Term 0 4 → Type where
  | app (arg : Term 0 4) (idRead : QFE.parse arg = some ⟨l,0,1⟩) :
      Spine l m (.app (YonedaEvaluation.atBase l m) (.app (YonedaEvaluation.transform l m 1) (.var (3 : Fin 4)) (.var (1 : Fin 4))) arg)

def bodySpine (l m : Nat) : Spine l m (YonedaEvaluation.body l m) := .app _ (QFE.source _)

theorem noStale (l m : Nat) (arg : Term 0 4) :
    ¬ Nonempty (Spine l m (.app (YonedaEvaluation.atBase l m) (.app (YonedaEvaluation.transform l m 1) (.var (3 : Fin 4)) (.var (2 : Fin 4))) arg)) := by
  rintro ⟨s⟩; cases s

theorem noBadFace (l m : Nat) : ¬ Nonempty (Spine l m
    (.app (YonedaEvaluation.atBase l m) (YonedaEvaluation.specialized l m) (QFE.badGuard l))) := by
  rintro ⟨s⟩; cases s with
  | app _ h => rw [(QFE.wrong_rejected _).1] at h; contradiction

/-- A readback at the actual identity leaf of the two applications.
Construct the joined vertex from the extracted section, rather than accepting
a representable point or an evaluation map as an input. -/
abbrev vEnv (X : BisimplicialSet.{u}) (a : Vertex X) (l : Nat) : QFE.Env (Δ[0] : SSet.{u}) X 4 :=
  fun s => if s = ⟨l,0,1⟩ then some (SSet.const a) else none
def extracted {X : BisimplicialSet.{u}} (a : Vertex X) (l : Nat) (arg : Term 0 4)
    (h : QFE.parse arg = some ⟨l,0,1⟩) : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋1⦌) :=
  (QFE.edge (vEnv X a l) arg).get (by simp [QFE.edge,h,vEnv])
theorem extracted_eq {X : BisimplicialSet.{u}} (a : Vertex X) (l : Nat) (arg : Term 0 4)
    (h : QFE.parse arg = some ⟨l,0,1⟩) : extracted a l arg h = SSet.const a ≫ X.σ 0 := by
  simp [extracted,QFE.edge,h,vEnv,QFE.shapeProjection]
  rfl
noncomputable def joined {X : BisimplicialSet.{u}} (a : Vertex X) (l : Nat) (arg : Term 0 4)
    (h : QFE.parse arg = some ⟨l,0,1⟩) : Vertex (covariantRepresentable X a) :=
  (covariantRepresentableObjEquiv X a 0 (op ⦋0⦌)).symm
    ⟨SSet.yonedaEquiv (extracted a l arg h), by
      rw [extracted_eq,SSet.yonedaEquiv_comp,SSet.yonedaEquiv_const]
      have old := (covariantRepresentableObjEquiv X a 0 (op ⦋0⦌) (QFE.columnId X a (op ⦋0⦌))).property
      rw [QFE.columnId_read,vertexInColumn_zero] at old
      simpa using old⟩
theorem joined_eq {X : BisimplicialSet.{u}} (a : Vertex X) (l : Nat) (arg : Term 0 4)
    (h : QFE.parse arg = some ⟨l,0,1⟩) : joined a l arg h = covariantRepresentableIdentity X a := by
  rw [← QFE.columnId_zero]
  apply (covariantRepresentableObjEquiv X a 0 (op ⦋0⦌)).injective
  apply Subtype.ext
  rw [joined,Equiv.apply_symm_apply,QFE.columnId_read]
  change SSet.yonedaEquiv (extracted a l arg h) = _
  rw [vertexInColumn_zero,extracted_eq,SSet.yonedaEquiv_comp,SSet.yonedaEquiv_const]

/-- Apply the supplied parameterized transformation to the reconstructed point
using its actual uncurried product map. Its base-square condition is carried by
the source mapping space, not substituted for the comparison theorem. -/
noncomputable def output {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (K : SSet.{u})
    (φ : K ⟶ verticalSliceMappingSpace p (covariantRepresentableProjection X a))
    {l m : Nat} {t : Term 0 4} (s : Spine l m t) : K ⟶ E.obj (op ⦋0⦌) := by
  cases s with
  | app arg ok =>
      let i := (vertexMapEquiv _).symm (joined a l arg ok)
      let F := (verticalSliceMappingSpaceHomEquiv p (covariantRepresentableProjection X a) K φ).val
      exact verticalParameterHomEquiv K E
        (CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from (verticalParameter K) ≫ i)
          (𝟙 (verticalParameter K)) ≫ F)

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

private theorem fstCast {E B : SSet.{u}} (f : E ⟶ B) {b b' : (Δ[0] : SSet.{u}) ⟶ B} (h : b = b') :
    eqToHom (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ B => pullback f z) h) ≫ pullback.fst f b' = pullback.fst f b := by
  cases h; simp

theorem output_eq {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (K : SSet.{u})
    (φ : K ⟶ verticalSliceMappingSpace p (covariantRepresentableProjection X a))
    {l m : Nat} {t : Term 0 4} (s : Spine l m t) :
    output p a K φ s = (φ ≫ covariantYonedaEvaluation p a) ≫ pullback.fst _ _ := by
  cases s with
  | app arg ok =>
    change verticalParameterHomEquiv K E (CartesianMonoidalCategory.lift
      (vertexObjectIsTerminal.from (verticalParameter K) ≫ (vertexMapEquiv _).symm (joined a l arg ok)) _ ≫
      verticalMappingFamilyEquiv _ _ K (φ ≫ pullback.fst _ _)) = _
    rw [joined_eq,specializeFamily,covariantYonedaEvaluation]
    simp only [Category.assoc]
    rw [fstCast _ (covariantRepresentableIdentityMap_projection X a)]
    simp only [verticalSlicePointEvaluation,pullback.lift_fst,covariantRepresentableIdentityMap]

/-- Independently check the strict-fiber equation, using the supplied family's
actual base-square condition and the chart's projection of the source argument. -/
theorem output_over {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (K : SSet.{u})
    (φ : K ⟶ verticalSliceMappingSpace p (covariantRepresentableProjection X a))
    {l m : Nat} {t : Term 0 4} (s : Spine l m t) :
    output p a K φ s ≫ p.app (op ⦋0⦌) = SSet.stdSimplex.isTerminalObj₀.from K ≫ SSet.const a := by
  cases s with
  | app arg ok =>
    let P := covariantRepresentableProjection X a
    let F := verticalSliceMappingSpaceHomEquiv p P K φ
    let V := verticalParameter K
    let tv := vertexObjectIsTerminal.from V
    let I := covariantRepresentableIdentityMap X a
    change verticalParameterHomEquiv K E (CartesianMonoidalCategory.lift
      (tv ≫ (vertexMapEquiv _).symm (joined a l arg ok)) (𝟙 V) ≫ F.val) ≫ _ = _
    rw [joined_eq,← vpost,Category.assoc,F.property,CartesianMonoidalCategory.lift_fst_assoc,Category.assoc]
    change verticalParameterHomEquiv K X (tv ≫ (I ≫ P)) = _
    rw [vpost,← covariantRepresentableIdentityMap_projection X a]
    change _ = _ ≫ verticalPointIso.hom ≫ (I ≫ P).app (op ⦋0⦌)
    rw [← Category.assoc]
    congr 1
    exact (SSet.stdSimplex.isTerminalObj₀.ofIso verticalPointIso).hom_ext _ _

/-- Full strict-fiber map on a vertical test object, not just a coincidence of
its vertices or the first projection. This construction does not call the
stock evaluation. -/
noncomputable def realize {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (K : SSet.{u})
    (φ : K ⟶ verticalSliceMappingSpace p (covariantRepresentableProjection X a))
    {l m : Nat} {t : Term 0 4} (s : Spine l m t) :
    K ⟶ pullback (p.app (op ⦋0⦌)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) :=
  pullback.lift (output p a K φ s) (SSet.stdSimplex.isTerminalObj₀.from K) (output_over p a K φ s)

theorem comparison {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (K : SSet.{u})
    (φ : K ⟶ verticalSliceMappingSpace p (covariantRepresentableProjection X a))
    {l m : Nat} {t : Term 0 4} (s : Spine l m t) :
    realize p a K φ s = φ ≫ covariantYonedaEvaluation p a := by
  apply pullback.hom_ext
  · rw [realize,pullback.lift_fst,output_eq]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem reindex {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) {K L : SSet.{u}}
    (r : L ⟶ K) (φ : K ⟶ verticalSliceMappingSpace p (covariantRepresentableProjection X a))
    (l m : Nat) : realize p a L (r ≫ φ) (bodySpine l m) = r ≫ realize p a K φ (bodySpine l m) := by
  rw [comparison,comparison,Category.assoc]

theorem atIdentityFamily (X : BisimplicialSet.{u}) (a : Vertex X) (l m : Nat) :
    realize (covariantRepresentableProjection X a) a (Δ[0] : SSet.{u})
      (covariantRepresentableIdentitySection X a) (bodySpine l m) ≫ pullback.fst _ _ =
    verticalPoint (covariantRepresentableIdentityMap X a) := by
  rw [comparison,Category.assoc,covariantYonedaEvaluation_identity]

/-- Instantiating at the identity test family gives equality of the entire
simplicial maps (not a weak equivalence or a model of all of C1). -/
theorem map_eq {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) (l m : Nat) :
    realize p a _ (𝟙 _) (bodySpine l m) = covariantYonedaEvaluation p a := by
  rw [comparison,Category.id_comp]

/-! The vertical parameter is not erased: actual evaluation of a nonconstant
over-terminal family returns the original map of vertical simplicial sets. -/
namespace Control
abbrev K := (Δ[1] : SSet.{0})
abbrev E : BisimplicialSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj K
abbrev X := vertexObject.{0}
noncomputable def a : Vertex X := (vertexMapEquiv X) (𝟙 X)
noncomputable def p : E ⟶ X := vertexObjectIsTerminal.from E
noncomputable def F : {g : covariantRepresentable X a ⊗ verticalParameter K ⟶ E //
    g ≫ p = CartesianMonoidalCategory.fst _ _ ≫ covariantRepresentableProjection X a} :=
  ⟨CartesianMonoidalCategory.snd _ _ ≫ (verticalParameterHomEquiv K E).symm (𝟙 K),
    vertexObjectIsTerminal.hom_ext _ _⟩
noncomputable def φ : K ⟶ verticalSliceMappingSpace p (covariantRepresentableProjection X a) :=
  (verticalSliceMappingSpaceHomEquiv p _ K).symm F
theorem nonconstant (l m : Nat) : output p a K φ (bodySpine l m) = 𝟙 K := by
  change verticalParameterHomEquiv K E
    (CartesianMonoidalCategory.lift _ (𝟙 _) ≫
      ((verticalSliceMappingSpaceHomEquiv p _ K) ((verticalSliceMappingSpaceHomEquiv p _ K).symm F)).val) = _
  rw [Equiv.apply_symm_apply]
  change verticalParameterHomEquiv K E
    (CartesianMonoidalCategory.lift _ (𝟙 _) ≫ CartesianMonoidalCategory.snd _ _ ≫ _) = _
  rw [CartesianMonoidalCategory.lift_snd_assoc,Category.id_comp,Equiv.apply_symm_apply]
theorem unequalEndpoints (l m : Nat) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ output p a K φ (bodySpine l m) ≠
    SSet.stdSimplex.δ (0 : Fin 2) ≫ output p a K φ (bodySpine l m) := by
  rw [nonconstant,Category.comp_id,Category.comp_id]
  exact QFE.Control.unequalCuts
end Control
#print axioms QFG.map_eq
#print axioms QFG.Control.nonconstant
#print axioms QFG.Control.unequalEndpoints

#print axioms QFG.accepted
#print axioms QFG.rejected
#print axioms QFG.checked
#print axioms QFG.noStale
#print axioms QFG.noBadFace
#print axioms QFG.extracted_eq
#print axioms QFG.joined_eq
#print axioms QFG.specializeFamily
#print axioms QFG.output_eq
#print axioms QFG.output_over
#print axioms QFG.comparison
#print axioms QFG.reindex
#print axioms QFG.atIdentityFamily
end QFG
