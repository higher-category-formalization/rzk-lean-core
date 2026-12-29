import RzkBridge.YonedaBinderApplication

open CategoryTheory Limits Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay (Over)
open RzkBridge.DependentProduct (proj abstractLift apply_abstract)
open RzkBridge.YonedaBinderApplication
open RzkCore.C1 RzkCore.C1.Judgment
open RzkSource.C1
open scoped Simplicial

noncomputable section

private abbrev X : BisimplicialSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj ((Functor.const SimplexCategoryᵒᵖ).obj (Bool : Type))
private abbrev I : SSet.{0} := Δ[1]
private abbrev T := verticalParameter I
private abbrev a : Vertex X := false
private abbrev R := covariantRepresentable X a
private abbrev r : R ⟶ X := index a
private abbrev E := R ⊗ T
private abbrev p : E ⟶ X := fst R T ≫ r
private abbrev fromPoint (Y : BisimplicialSet.{0}) := vertexObjectIsTerminal.from Y
private abbrev args := pullback (fromPoint T) (r ≫ fromPoint X)

private def movingFamily : Over (coefficient p a) (pullback.snd (fromPoint T) (r ≫ fromPoint X)) := by
  let x : args ⟶ R := pullback.snd _ _
  let g : args ⟶ E := lift x (pullback.fst _ _)
  refine ⟨pullback.lift g x ?_, pullback.lift_snd _ _ _⟩
  simp [g, p]

private def flat :
    Over (proj (r ≫ fromPoint X) (coefficient p a)) (fromPoint T) :=
  abstractLift (r ≫ fromPoint X) (coefficient p a) (fromPoint T) movingFamily

private def nested : Assignment p a T := (flatAssignment p a).symm flat

private abbrev evaluated := interpret p a nested (Step.named (l := 0) (m := 0))

-- Application at the named identity retains the whole moving vertical interval.
private theorem evaluated_parameter : evaluated.val ≫ snd R T = 𝟙 T := by
  change (applyIdentity p a nested).val ≫ pullback.fst p r ≫ snd R T = _
  rw [applyIdentity_flat, RzkBridge.DependentProduct.applyAtArgument_eq]
  have h : flatAssignment p a nested = flat := (flatAssignment p a).apply_symm_apply flat
  rw [h, flat, apply_abstract]
  simp [movingFamily, Category.assoc]

-- There is no constant-zero replacement for the moving parameter.
example :
    evaluated.val ≫ snd R T ≠ horizontalColumnFunctors.flip.map
      (verticallyDiscrete.map (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : I ⟶ I)) := by
  intro h
  rw [evaluated_parameter] at h
  have h₀ : 𝟙 I = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : I ⟶ I) :=
    NatTrans.congr_app h (op ⦋0⦌)
  let j : (Δ[0] : SSet.{0}) ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  have q := congrArg SSet.yonedaEquiv (congrArg (j ≫ ·) h₀)
  rw [Category.comp_id, SSet.comp_const] at q
  simp only [j, SSet.yonedaEquiv_const] at q
  exact Fin.zero_ne_one (SSet.stdSimplex.obj₀Equiv.symm.injective q.symm)

private theorem index_vertex (t : (R.obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    (r.app (op ⦋0⦌)).app (op ⦋0⦌) t = a := by
  rw [covariantRepresentableProjection_objEquiv]
  exact (covariantRepresentableObjEquiv X a 0 _ t).property.trans (vertexInColumn_zero X a)

private abbrev otherPoint : (Δ[0] : SSet.{0}) ⟶ X.obj (op ⦋0⦌) :=
  SSet.const (true : Vertex X)

-- The coefficient depends on the base point: its other fiber has no vertex.
example : IsEmpty ((pullback (p.app (op ⦋0⦌)) otherPoint).obj (op ⦋0⦌)) := by
  refine ⟨fun t => Bool.false_ne_true ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := p.app (op ⦋0⦌)) (g := otherPoint)) (op ⦋0⦌)) t
  change (r.app (op ⦋0⦌)).app (op ⦋0⦌)
    (((fst R T).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((pullback.fst (p.app (op ⦋0⦌)) otherPoint).app (op ⦋0⦌) t)) = true at h
  exact (index_vertex _).symm.trans h

private abbrev initialParameter : verticalParameter (Δ[0] : SSet.{0}) ⟶ T :=
  horizontalColumnFunctors.flip.map
    (verticallyDiscrete.map (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))))

example : (flatAssignment p a (restrict p a nested initialParameter)).val =
    initialParameter ≫ (flatAssignment p a nested).val :=
  flatAssignment_restrict p a nested initialParameter

example : CheckedTyping (YonedaEvaluation.withMap 0 0) (Yoneda.argument 0 0)
    (YonedaEvaluation.value 0 0 1 (YonedaEvaluation.base 0 2)) :=
  Step.checked .named

-- Using the slot of C for the point argument does not realize the checked spine.
example : IsEmpty (Step 0 0
    (.app (YonedaEvaluation.transform 0 0 1) (.var (3 : Fin 4)) (.var (2 : Fin 4)))
    (.pi (YonedaEvaluation.atBase 0 0))) :=
  ⟨fun h => by cases h⟩
