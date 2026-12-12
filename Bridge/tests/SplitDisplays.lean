import RzkBridge.OrdinalExtension
import RzkBridge.SplitDisplays
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory Functor Limits Opposite HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial SSet.modelCategoryQuillen

private abbrev vertical : Type ⥤ SSet.{0} := Functor.const Degree
private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  vertical ⋙ (Functor.const Degree : SSet.{0} ⥤ BisimplicialSet.{0})

private def atZero : Degree := op ⦋0⦌

private theorem constant_map {A B : Type} (f : vertical.obj A ⟶ vertical.obj B) :
    vertical.map (f.app atZero) = f := by
  apply NatTrans.ext
  funext d
  let arrow : atZero ⟶ d := (SimplexCategory.const d.unop ⦋0⦌ 0).op
  have h := f.naturality arrow
  change 𝟙 A ≫ f.app d = f.app atZero ≫ 𝟙 B at h
  change f.app atZero = f.app d
  rw [Category.id_comp] at h
  exact h.symm

-- Adapted from Keima Akasaka's `constantWeightIso` (72bc3d8c94b85077db5666f3292cb524c976a144)
-- at lean-formalizations pin 0bb42177c82e871c4fb893f1091acb0057179442, under the MIT grant.
-- See LEAN-FORMALIZATIONS-LICENSE-MIT for the upstream notice.
-- https://github.com/higher-category-formalization/lean-formalizations/blob/0bb42177c82e871c4fb893f1091acb0057179442/LeanFormalizations/CompleteSegalSpaces/DiscreteExample.lean
private def weightedConst (A : Type) (K : SSet.{0}) :
    vertical.obj (K ⟶ vertical.obj A) ≅ horizontalWeightedLimit (discrete.obj A) K :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {d e} α => by
    apply ConcreteCategory.hom_ext
    intro k
    have same : whiskerLeft (discrete.obj A)
        ((evaluation Degree (Type 0)).map α) = 𝟙 (vertical.obj A) := by
      ext n a
      rfl
    change k ≫ whiskerLeft (discrete.obj A) ((evaluation Degree (Type 0)).map α) = k
    rw [same, Category.comp_id]

private noncomputable def pullbackConst {X Y Z : SSet.{0}} {A B C : Type}
    (x : vertical.obj A ≅ X) (y : vertical.obj B ≅ Y) (z : vertical.obj C ≅ Z)
    (f : X ⟶ Z) (g : Y ⟶ Z) :
    vertical.obj (pullback ((x.hom ≫ f ≫ z.inv).app atZero) ((y.hom ≫ g ≫ z.inv).app atZero)) ≅
      pullback f g := by
  let f₀ := (x.hom ≫ f ≫ z.inv).app atZero
  let g₀ := (y.hom ≫ g ≫ z.inv).app atZero
  have h₁ : vertical.map f₀ ≫ z.hom = x.hom ≫ f := by
    rw [constant_map (x.hom ≫ f ≫ z.inv)]
    simp
  have h₂ : vertical.map g₀ ≫ z.hom = y.hom ≫ g := by
    rw [constant_map (y.hom ≫ g ≫ z.inv)]
    simp
  let k := pullback.map (vertical.map f₀) (vertical.map g₀) f g x.hom y.hom z.hom h₁ h₂
  exact PreservesPullback.iso vertical f₀ g₀ ≪≫ asIso k

private theorem reedy_discrete {A B : Type} (p : A ⟶ B) :
    IsReedyFibration (discrete.map p) := by
  intro n
  let f := discrete.map p
  let K := (∂Δ[n] : SSet.{0})
  let e := pullbackConst (weightedConst A K) (Iso.refl (vertical.obj B)) (weightedConst B K)
    (horizontalWeightedLimitMap f K) (matchingMap (discrete.obj B) n)
  let r := relativeMatchingMap f n
  have hd : Fibration (r ≫ e.inv) := SSet.fibration_of_const _
  let J := SSet.modelCategoryQuillen.J
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    ((J.rlp.cancel_right_of_respectsIso r e.inv).1 ((SSet.modelCategoryQuillen.fibration_iff _).1 hd))

private def classify : Fin 3 ⟶ Bool := ↾fun i => i != 0
private def select : Fin 3 ⟶ Fin 3 := ↾fun i => (2 : Fin 3) - i

private def varying : SmallReedyDisplay (discrete.obj Bool) Cardinal.aleph0.{0} where
  total := discrete.obj (Fin 3)
  proj := discrete.map classify
  reedy := reedy_discrete classify
  small := by
    intro m n b
    have : Finite (Fiber (discrete.map classify) b) := by
      change Finite {i : Fin 3 // classify i = b}
      infer_instance
    simpa only [Cardinal.lift_id] using (Cardinal.lt_aleph0_of_finite (Fiber (discrete.map classify) b))

private abbrev A := NamedDisplay.ofDisplay varying
private abbrev middle := discrete.obj (Fin 3)
private abbrev source := discrete.obj (Fin 3)
private abbrev first : middle ⟶ discrete.obj Bool := discrete.map classify
private abbrev second : source ⟶ middle := discrete.map select
private noncomputable abbrev model := splitDisplays.{0, 0} Cardinal.aleph0
private noncomputable abbrev comp := splitDisplayComprehension.{0, 0} Cardinal.aleph0

private noncomputable def chosen : Semantics.Section model (A.reindex (second ≫ first)) :=
  ⟨pullback.lift (𝟙 source) second (by
    change 𝟙 source ≫ ((second ≫ first) ≫ 𝟙 (discrete.obj Bool)) = second ≫ first
    simp only [Category.id_comp, Category.comp_id]), pullback.lift_fst _ _ _⟩

private noncomputable def paired := (comp.pair (second ≫ first) A chosen).val

-- Both successive context changes act on the same varying fibers.
example :
    Semantics.changeSource (M := model) (A.reindex_comp first second)
      (A.cartesianMap (second ≫ first)) = (A.reindex first).cartesianMap second ≫ A.cartesianMap first :=
  A.square_comp first second

private theorem pairedProjection : paired ≫ A.proj = second ≫ first :=
  (comp.pair (second ≫ first) A chosen).property

private theorem pairedDisplayLeg : paired ≫ A.displayLeg = second := by
  change (chosen.val ≫ A.cartesianMap (second ≫ first)) ≫ A.displayLeg = second
  rw [Category.assoc, NamedDisplay.cartesianMap_displayLeg]
  exact pullback.lift_snd _ _ _

example :
    (comp.reindex paired (comp.generic A)).transport
      ((model.reindexTy_comp A.proj paired A).symm.trans
        (congrArg (fun s => model.reindexTy s A) (comp.pair (second ≫ first) A chosen).property)) = chosen :=
  comp.reindex_generic_pair (second ≫ first) A chosen

example : ((paired ≫ A.proj).app atZero).app atZero (0 : Fin 3) = true := by
  rw [pairedProjection]
  rfl

example : ((paired ≫ A.proj).app atZero).app atZero (2 : Fin 3) = false := by
  rw [pairedProjection]
  rfl

example : ((paired ≫ A.proj).app atZero).app atZero (1 : Fin 3) = true := by
  rw [pairedProjection]
  rfl

example : ((paired ≫ A.displayLeg).app atZero).app atZero (0 : Fin 3) = (2 : Fin 3) := by
  rw [pairedDisplayLeg]
  rfl

example : ((paired ≫ A.displayLeg).app atZero).app atZero (1 : Fin 3) = (1 : Fin 3) := by
  rw [pairedDisplayLeg]
  rfl

private theorem independentPullback :
    IsPullback (pullback.snd (second ≫ first) A.proj) (pullback.fst (second ≫ first) A.proj)
      A.proj (second ≫ first) :=
  (IsPullback.of_hasPullback (second ≫ first) A.proj).flip

example :
    (A.comparePullback (second ≫ first) independentPullback).hom ≫ pullback.fst _ _ =
      (A.reindex (second ≫ first)).proj :=
  A.comparePullback_proj _ independentPullback

example :
    (A.comparePullback (second ≫ first) independentPullback).hom ≫ pullback.snd _ _ =
      A.cartesianMap (second ≫ first) :=
  A.comparePullback_original _ independentPullback

example (x : Fin 3) :
    Cardinal.mk (Fiber (A.baseChange (second ≫ first)).display.proj
      (m := atZero) (n := atZero) x) < Cardinal.aleph0 := by
  simpa only [Cardinal.lift_id] using (A.baseChange (second ≫ first)).display.small (m := atZero) (n := atZero) x

#print axioms NamedDisplay.baseChange
#print axioms NamedDisplay.comparePullback
#print axioms NamedDisplay.extension_fibrant
#print axioms splitDisplayComprehension

-- Classify the same varying display by an actual map into ordinal codes.
private noncomputable abbrev coordinates := varying.ordinalCharts (le_refl _)
private noncomputable abbrev selected := RealizedTable.ofCharts varying coordinates

example : decodeOrdinal (second ≫ first ≫ selected.code) =
    (selected.reindex first).reindex second := by
  rw [decodeOrdinal_precomp, decodeOrdinal_precomp, decodeOrdinal_code]

example : RealizedTable.ofCharts (decodeOrdinal selected.code).display
    (decodeOrdinal selected.code).charts = selected := by
  rw [RealizedTable.ofCharts_display, decodeOrdinal_code]

-- Two points over true remain distinct in the generic fiber, even after
-- the choice of an ordinal presentation and the cartesian comparison.
example :
    Nontrivial (Fiber (ordinalGeneric Cardinal.aleph0.{0} Cardinal.aleph0).proj
      ((selected.code.app atZero).app atZero true)) := by
  obtain ⟨a, ha⟩ := OrdinalCharts.classifies (A := varying) coordinates
  let e := fiberEquiv ha (m := atZero) (n := atZero) true
  let p : Fiber varying.proj (m := atZero) (n := atZero) true := ⟨(1 : Fin 3), rfl⟩
  let q : Fiber varying.proj (m := atZero) (n := atZero) true := ⟨(2 : Fin 3), rfl⟩
  exact ⟨e p, e q, fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val (e.injective h))⟩

example :
    Subsingleton (Fiber (ordinalGeneric Cardinal.aleph0.{0} Cardinal.aleph0).proj
      ((selected.code.app atZero).app atZero false)) := by
  obtain ⟨a, ha⟩ := OrdinalCharts.classifies (A := varying) coordinates
  let e := fiberEquiv ha (m := atZero) (n := atZero) false
  refine ⟨fun x y => e.symm.injective ?_⟩
  have aux : ∀ i : Fin 3, classify i = false → i = 0 := by decide
  exact Subtype.ext ((aux _ (e.symm x).property).trans (aux _ (e.symm y).property).symm)

#print axioms OrdinalTable.regular_of_bisimplex
#print axioms OrdinalTable.Regular.action_comp
#print axioms OrdinalTable.Regular.action_reindex
#print axioms OrdinalCharts.action_label
#print axioms OrdinalTable.Regular.charts_table
#print axioms OrdinalTable.Regular.reindex_isPullback
#print axioms OrdinalCharts.comparison_isIso
#print axioms OrdinalCharts.comparison_isPullback
#print axioms OrdinalTable.projection_of_bisimplex
#print axioms OrdinalTable.realizable_of_bisimplex
#print axioms decodeOrdinal_precomp
#print axioms ordinalCodeEquiv
#print axioms RealizedTable.ofCharts_display
#print axioms RealizedTable.display_reindex
#print axioms ordinalGeneric
#print axioms decodeOrdinal_isPullback
#print axioms OrdinalCharts.classifies
#print axioms isReedyFibrant_iff_of_isTerminal
#print axioms isReedyFibrant_iff_extends
#print axioms mono_of_reedyGeneratingTrivialCofibrations
#print axioms ordinalCodes_fibrant_iff
