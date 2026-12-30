import RzkBridge.OrdinalIdentity
import RzkBridge.VerticalSides
import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting

/-!
# Covariant lifts in bisimplicial contexts

RS17 §8 forms the sum of an endpoint and a lift of the directed interval
with its initial value prescribed. The endpoint is forced by the lift.
The relative internal-hom arrow represents these lifts in the entire
bisimplicial context. A covariant witness specifies one center and one
vertical contraction over that arrow. Terminal evaluation gives the path
used in §9 for the constant identity lift and for a supplied representable
lift. These constructions use the literal horizontal interval.
-/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed MorphismProperty
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge.CovariantLiftContext

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev interval : BisimplicialSet.{u} := verticallyDiscrete.obj (Δ[1] : SSet.{u})

/-- The given horizontal vertex of the directed interval. -/
def endpoint (i : Fin 2) : vertexObject.{u} ⟶ interval.{u} :=
  verticallyDiscrete.map (SSet.stdSimplex.map (SimplexCategory.const _ _ i))

/-- Insert the endpoint into a possibly horizontally moving context. -/
def entry (T : BisimplicialSet.{u}) (i : Fin 2) : T ⟶ interval ⊗ T :=
  lift (vertexObjectIsTerminal.from T ≫ endpoint i) (𝟙 T)

@[reassoc (attr := simp)]
theorem entry_snd (T : BisimplicialSet.{u}) (i : Fin 2) :
    entry T i ≫ snd interval T = 𝟙 T := rfl

@[reassoc (attr := simp)]
theorem entry_natural {S T : BisimplicialSet.{u}} (g : S ⟶ T) (i : Fin 2) :
    entry S i ≫ (interval ◁ g) = g ≫ entry T i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.whiskerLeft_fst, entry,
      CartesianMonoidalCategory.lift_fst, Category.assoc]
    exact (congrArg (· ≫ endpoint i) (vertexObjectIsTerminal.hom_ext
      (vertexObjectIsTerminal.from S) (g ≫ vertexObjectIsTerminal.from T))).trans
      (Category.assoc _ _ _)
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, entry_snd_assoc,
      entry_snd, Category.comp_id]

private theorem whisker_endpoint (T : BisimplicialSet.{u}) (i : Fin 2) :
    endpoint i ▷ T = snd vertexObject T ≫ entry T i := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
    change fst vertexObject T ≫ endpoint i =
      snd vertexObject T ≫ vertexObjectIsTerminal.from T ≫ endpoint i
    rw [← Category.assoc,
      vertexObjectIsTerminal.hom_ext (snd vertexObject T ≫ vertexObjectIsTerminal.from T) (fst _ _)]
  · rw [CartesianMonoidalCategory.whiskerRight_snd, Category.assoc, entry_snd,
      Category.comp_id]

variable {X E T S : BisimplicialSet.{u}} (p : E ⟶ X)

/-- The pullback of the target's arrow object and the source's object of initial values. -/
abbrev comparison :=
  Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (endpoint 0) p

/-- The dependent sum `Σ v, dhom(f,u,v)` has a forced value of `v`.
Its remaining data are the whole lift, including its two-dimensional cells. -/
abbrev Lifts (f : interval ⊗ T ⟶ X) (a : T ⟶ E) :=
  {g : interval ⊗ T ⟶ E // g ≫ p = f ∧ entry T 0 ≫ g = a}

/-- The literal dependent sum keeps the terminal value and its full
two-ended lift. Forgetting the terminal value is an equivalence because
that value is the terminal restriction of the lift. -/
def endpointSumEquiv {f : interval ⊗ T ⟶ X} {a : T ⟶ E} :
    Lifts p f a ≃ (Σ b : T ⟶ E, {g : interval ⊗ T ⟶ E //
      g ≫ p = f ∧ entry T 0 ≫ g = a ∧ entry T 1 ≫ g = b}) where
  toFun d := ⟨entry T 1 ≫ d.val, d.val, d.property.1, d.property.2, rfl⟩
  invFun d := ⟨d.2.val, d.2.property.1, d.2.property.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨b, g, _, _, h⟩
    cases h
    rfl

private theorem uncurry_start (g : T ⟶ (ihom interval).obj E) :
    uncurry (g ≫ (MonoidalClosed.pre (endpoint 0)).app E) =
      snd vertexObject T ≫ entry T 0 ≫ uncurry g := by
  rw [MonoidalClosed.uncurry_pre_app, whisker_endpoint, Category.assoc]

/-- Classify the actual underlying arrow and initial value in the pullback. -/
def arguments (f : interval ⊗ T ⟶ X) (a : T ⟶ E) (ha : a ≫ p = entry T 0 ≫ f) :
    T ⟶ (comparison p).pt :=
  (comparison p).isPullback.lift (curry (snd vertexObject T ≫ a)) (curry f) (by
    apply uncurry_injective
    change uncurry (curry (snd vertexObject T ≫ a) ≫ (ihom vertexObject).map p) =
      uncurry (curry f ≫ (MonoidalClosed.pre (endpoint 0)).app X)
    rw [uncurry_natural_right, uncurry_curry, uncurry_start, uncurry_curry, Category.assoc, ha])

@[reassoc (attr := simp)]
theorem arguments_fst {f : interval ⊗ T ⟶ X} {a : T ⟶ E}
    (ha : a ≫ p = entry T 0 ≫ f) :
    arguments p f a ha ≫ (comparison p).fst = curry (snd vertexObject T ≫ a) :=
  (comparison p).isPullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem arguments_snd {f : interval ⊗ T ⟶ X} {a : T ⟶ E}
    (ha : a ≫ p = entry T 0 ≫ f) :
    arguments p f a ha ≫ (comparison p).snd = curry f :=
  (comparison p).isPullback.lift_snd _ _ _

private theorem classifies {f : interval ⊗ T ⟶ X} {a : T ⟶ E}
    (ha : a ≫ p = entry T 0 ≫ f) (g : T ⟶ (ihom interval).obj E) :
    g ≫ (comparison p).π = arguments p f a ha ↔
      uncurry g ≫ p = f ∧ entry T 0 ≫ uncurry g = a := by
  have first :
      (g ≫ (comparison p).π) ≫ (comparison p).fst = arguments p f a ha ≫ (comparison p).fst ↔
        entry T 0 ≫ uncurry g = a := by
    rw [Category.assoc, (comparison p).π_fst, arguments_fst, ← uncurry_injective.eq_iff,
      uncurry_curry]
    change uncurry (g ≫ (MonoidalClosed.pre (endpoint 0)).app E) = _ ↔ _
    rw [uncurry_start]
    constructor
    · intro h
      simpa only [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp] using
        congrArg (lift (vertexObjectIsTerminal.from T) (𝟙 T) ≫ ·) h
    · intro h
      rw [h]
  have second :
      (g ≫ (comparison p).π) ≫ (comparison p).snd = arguments p f a ha ≫ (comparison p).snd ↔
        uncurry g ≫ p = f := by
    rw [Category.assoc, (comparison p).π_snd, arguments_snd, ← uncurry_injective.eq_iff, uncurry_curry]
    exact Iff.of_eq (congrArg (· = f) (uncurry_natural_right g p))
  exact ⟨fun h => ⟨second.mp (congrArg (· ≫ (comparison p).snd) h),
    first.mp (congrArg (· ≫ (comparison p).fst) h)⟩,
    fun h => (comparison p).hom_ext (first.mpr h.2) (second.mpr h.1)⟩

/-- Read a generalized section as the whole displayed lift. -/
def liftEquiv {f : interval ⊗ T ⟶ X} {a : T ⟶ E} (ha : a ≫ p = entry T 0 ≫ f) :
    {g // g ≫ (comparison p).π = arguments p f a ha} ≃ Lifts p f a :=
  ((ihom.adjunction interval).homEquiv T E).symm.subtypeEquiv (classifies p ha)

@[simp]
theorem liftEquiv_val {f : interval ⊗ T ⟶ X} {a : T ⟶ E}
    (ha : a ≫ p = entry T 0 ≫ f) (g : {g // g ≫ (comparison p).π = arguments p f a ha}) :
    (liftEquiv p ha g).val = uncurry g.val := rfl

@[simp]
theorem liftEquiv_symm_val {f : interval ⊗ T ⟶ X} {a : T ⟶ E}
    (ha : a ≫ p = entry T 0 ≫ f) (d : Lifts p f a) :
    ((liftEquiv p ha).symm d).val = curry d.val := rfl

theorem arguments_restrict {f : interval ⊗ T ⟶ X} {a : T ⟶ E}
    (ha : a ≫ p = entry T 0 ≫ f) (v : S ⟶ T) :
    arguments p ((interval ◁ v) ≫ f) (v ≫ a)
      (by simp only [Category.assoc, ha, ← entry_natural_assoc]) =
        v ≫ arguments p f a ha := by
  apply (comparison p).hom_ext
  · simp only [Category.assoc, arguments_fst, ← curry_natural_left,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  · simp only [Category.assoc, arguments_snd, curry_natural_left]

/-- A section and its contraction, both over the given base and in the full
bisimplicial context. This is center-first, as in the source contraction. -/
structure Witness {D B : BisimplicialSet.{u}} (q : D ⟶ B) where
  center : B ⟶ D
  center_over : center ≫ q = 𝟙 B
  contraction : D ⊗ verticalInterval ⟶ D
  contraction_over : contraction ≫ q = fst D verticalInterval ≫ q
  contraction_zero : verticalEndpoint D 0 ≫ contraction = q ≫ center
  contraction_one : verticalEndpoint D 1 ≫ contraction = 𝟙 D

private instance monoSides (D : BisimplicialSet.{u}) : Mono (D ◁ verticalSidesInclusion.{u}) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m =>
    (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 ?_
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  let k := (verticalSidesInclusion.{u}.app m).app n
  change (x, k i) = (y, k j) at h
  have hi : Function.Injective k := (mono_iff_injective k).1 inferInstance
  have hxy : x = y := congrArg (fun z : (D.obj m).obj n × (verticalInterval.obj m).obj n =>
    z.1) h
  have hij : i = j := hi (congrArg (fun z : (D.obj m).obj n × (verticalInterval.obj m).obj n =>
    z.2) h)
  exact Prod.ext hxy hij

/-- Extend the two supplied endpoints along the genuine vertical cylinder. -/
theorem exists_path {D B : BisimplicialSet.{u}} {q : D ⟶ B}
    (hq : (monomorphisms BisimplicialSet.{u}).rlp q) {a b : T ⟶ D} (h : a ≫ q = b ≫ q) :
    ∃ H : T ⊗ verticalInterval ⟶ D, H ≫ q = fst T verticalInterval ≫ a ≫ q ∧
      verticalEndpoint T 0 ≫ H = a ∧ verticalEndpoint T 1 ≫ H = b := by
  let l := fst T verticalInterval ≫ a
  let r := fst T verticalInterval ≫ b
  let sides := verticalEndpoint (T ⊗ verticalSides) 0 ≫ verticalSideCylinder l r
  have sideZero : verticalSide T 0 ≫ sides = a := by
    simp [sides, l, ← verticalEndpoint_whiskerRight_assoc]
  have sideOne : verticalSide T 1 ≫ sides = b := by
    simp [sides, r, ← verticalEndpoint_whiskerRight_assoc]
  let j := T ◁ verticalSidesInclusion
  have sq : CommSq sides j q (fst T verticalInterval ≫ a ≫ q) := by
    constructor
    apply verticalSide_hom_ext
    intro i
    fin_cases i
    · change verticalSide T 0 ≫ sides ≫ q = verticalSide T 0 ≫ j ≫ _
      rw [← Category.assoc (verticalSide T 0) sides, sideZero,
        verticalSide_inclusion_assoc, verticalEndpoint_fst_assoc]
    · change verticalSide T 1 ≫ sides ≫ q = verticalSide T 1 ≫ j ≫ _
      rw [← Category.assoc (verticalSide T 1) sides, sideOne,
        verticalSide_inclusion_assoc, verticalEndpoint_fst_assoc, h]
  let : sq.HasLift := (hq j inferInstance).sq_hasLift sq
  exact ⟨sq.lift, sq.fac_right, by rw [← verticalSide_inclusion, Category.assoc, sq.fac_left, sideZero],
    by rw [← verticalSide_inclusion, Category.assoc, sq.fac_left, sideOne]⟩

/-- A genuine Reedy trivial comparison supplies the witness over its whole
input object. Applying the witness at an input uses only restriction. -/
def Witness.ofReedyTrivial {D B : BisimplicialSet.{u}} {q : D ⟶ B}
    (hq : IsReedyTrivialFibration q) : Witness q := by
  let hl := (isReedyTrivialFibration_iff_rlp_monomorphisms q).1 hq
  have sq : CommSq (initial.to D) (initial.to B) q (𝟙 B) := ⟨initial.hom_ext _ _⟩
  let : sq.HasLift := (hl (initial.to B) inferInstance).sq_hasLift sq
  let s := sq.lift
  have hs : s ≫ q = 𝟙 B := sq.fac_right
  have h : (q ≫ s) ≫ q = (𝟙 D) ≫ q := by simp [hs]
  let ex := exists_path hl h
  refine ⟨s, hs, Classical.choose ex, ?_, (Classical.choose_spec ex).2.1,
    (Classical.choose_spec ex).2.2⟩
  simpa only [Category.assoc, hs, Category.comp_id] using (Classical.choose_spec ex).1

/-- Evaluate a whole lift at its terminal vertex, the first projection of
the dependent sum in RS17 §8. -/
def terminalMap (E : BisimplicialSet.{u}) : (ihom interval).obj E ⟶ E :=
  entry _ 1 ≫ (ihom.ev interval).app E

@[reassoc]
theorem terminal_apply (z : T ⟶ (ihom interval).obj E) :
    z ≫ terminalMap E = entry T 1 ≫ uncurry z := by
  rw [terminalMap, ← Category.assoc, ← entry_natural, Category.assoc, uncurry_eq]

@[reassoc]
theorem terminal_post :
    terminalMap E ≫ p = (ihom interval).map p ≫ terminalMap X := by
  rw [terminalMap, Category.assoc, ← uncurry_id_eq_ev, ← uncurry_natural_right, Category.id_comp,
    terminal_apply]

/-- A Reedy trivial coefficient supplies the all-context lifting
hypothesis for the actual horizontal initial-end comparison. -/
theorem comparison_of_trivial (hp : IsReedyTrivialFibration p) :
    IsReedyTrivialFibration (comparison p).π := by
  apply (isReedyTrivialFibration_iff_rlp_monomorphisms _).2
  intro A B j hj
  let : Mono j := hj
  let : Mono (endpoint 0 : vertexObject.{u} ⟶ interval) :=
    vertexObjectIsTerminal.mono_from _
  let S := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) (endpoint 0) j
  apply (internalHomAdjunction₂.hasLiftingProperty_iff S (comparison p)).1
  apply (isReedyTrivialFibration_iff_rlp_monomorphisms p).1 hp
  apply (NatTrans.mono_iff_mono_app _).2
  intro m
  let row : (curriedTensor SSet.{u}).PushoutObjObj ((endpoint 0).app m) (j.app m) :=
    { pt := S.pt.obj m
      inl := S.inl.app m
      inr := S.inr.app m
      isPushout := S.isPushout.app m
      ι := S.ι.app m
      inl_ι := NatTrans.congr_app S.inl_ι m
      inr_ι := NatTrans.congr_app S.inr_ι m }
  let : Mono ((endpoint 0 : vertexObject.{u} ⟶ interval).app m) :=
    (NatTrans.mono_iff_mono_app _).1 inferInstance m
  let : Mono (j.app m) := (NatTrans.mono_iff_mono_app _).1 hj m
  exact SSet.mono_pushoutProduct row

variable (w : Witness (comparison p).π)

/-- Read `center-contraction (dhom-from …) (h …)` in the supplied witness. -/
def chosen {f : interval ⊗ T ⟶ X} {a : T ⟶ E} (ha : a ≫ p = entry T 0 ≫ f) :
    Lifts p f a :=
  liftEquiv p ha ⟨arguments p f a ha ≫ w.center, by
    rw [Category.assoc, w.center_over, Category.comp_id]⟩

/-- The specified transport is the terminal value of that same chosen lift. -/
def transport {f : interval ⊗ T ⟶ X} {a : T ⟶ E} (ha : a ≫ p = entry T 0 ≫ f) : T ⟶ E :=
  arguments p f a ha ≫ w.center ≫ terminalMap E

theorem transport_eq {f : interval ⊗ T ⟶ X} {a : T ⟶ E} (ha : a ≫ p = entry T 0 ≫ f) :
    transport p w ha = entry T 1 ≫ (chosen p w ha).val := by
  rw [transport, ← Category.assoc, terminal_apply, chosen, liftEquiv_val]

theorem chosen_restrict {f : interval ⊗ T ⟶ X} {a : T ⟶ E}
    (ha : a ≫ p = entry T 0 ≫ f) (v : S ⟶ T) :
    (chosen p w (f := (interval ◁ v) ≫ f) (a := v ≫ a)
      (by simp only [Category.assoc, ha, ← entry_natural_assoc])).val =
        (interval ◁ v) ≫ (chosen p w ha).val := by
  simp only [chosen, liftEquiv_val]
  rw [arguments_restrict p ha v, Category.assoc, uncurry_natural_left]

/-- The geometric `first-path-Σ` of the supplied contraction at the actual
displayed lift. It retains the entire path; only the lift's endpoint is projected. -/
def uniquenessPath {f : interval ⊗ T ⟶ X} {a : T ⟶ E} (d : Lifts p f a) :
    T ⊗ verticalInterval ⟶ E :=
  (curry d.val ▷ verticalInterval) ≫ w.contraction ≫ terminalMap E

theorem uniqueness_zero {f : interval ⊗ T ⟶ X} {a : T ⟶ E}
    (ha : a ≫ p = entry T 0 ≫ f) (d : Lifts p f a) :
    verticalEndpoint T 0 ≫ uniquenessPath p w d = transport p w ha := by
  have h := (classifies p ha (curry d.val)).2 (by simpa only [uncurry_curry] using d.property)
  have zero : verticalEndpoint ((ihom interval).obj E) 0 ≫ w.contraction =
      (comparison p).π ≫ w.center := w.contraction_zero
  rw [uniquenessPath, verticalEndpoint_whiskerRight_assoc, reassoc_of% zero, reassoc_of% h,
    transport]

theorem uniqueness_one {f : interval ⊗ T ⟶ X} {a : T ⟶ E} (d : Lifts p f a) :
    verticalEndpoint T 1 ≫ uniquenessPath p w d = entry T 1 ≫ d.val := by
  have one : verticalEndpoint ((ihom interval).obj E) 1 ≫ w.contraction = 𝟙 _ :=
    w.contraction_one
  rw [uniquenessPath, verticalEndpoint_whiskerRight_assoc, reassoc_of% one,
    terminal_apply, uncurry_curry]

theorem uniqueness_over {f : interval ⊗ T ⟶ X} {a : T ⟶ E} (d : Lifts p f a) :
    uniquenessPath p w d ≫ p = fst T verticalInterval ≫ entry T 1 ≫ f := by
  have hc : w.contraction ≫ (comparison p).π =
      fst ((ihom interval).obj E) verticalInterval ≫ (comparison p).π := w.contraction_over
  have hs : (comparison p).π ≫ (comparison p).snd = (ihom interval).map p := (comparison p).π_snd
  have over :
      (curry d.val ▷ verticalInterval) ≫ w.contraction ≫ (comparison p).π =
        fst T verticalInterval ≫ curry d.val ≫ (comparison p).π := by
    rw [hc, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  calc
    _ = (curry d.val ▷ verticalInterval) ≫ w.contraction ≫ (comparison p).π ≫
        (comparison p).snd ≫ terminalMap X := by
      simp only [uniquenessPath, Category.assoc, terminal_post, reassoc_of% hs]
    _ = fst T verticalInterval ≫ curry d.val ≫ (ihom interval).map p ≫ terminalMap X := by
      rw [reassoc_of% over, reassoc_of% hs]
    _ = _ := by
      rw [← curry_natural_right_assoc, d.property.1, terminal_apply, uncurry_curry]

theorem transport_over {f : interval ⊗ T ⟶ X} {a : T ⟶ E}
    (ha : a ≫ p = entry T 0 ≫ f) :
    transport p w ha ≫ p = entry T 1 ≫ f := by
  rw [transport_eq, Category.assoc, (chosen p w ha).property.1]

private def targetSection {x : T ⟶ X} (b : T ⟶ E) (hb : b ≫ p = x) :
    T ⟶ pullback p x :=
  pullback.lift b (𝟙 _) (hb.trans (Category.id_comp _).symm)

/-- Read the projected contraction in the existing geometric identity
display of the strict fiber over the literal target of the moving arrow. -/
def uniquenessId {f : interval ⊗ T ⟶ X} {a : T ⟶ E} (ha : a ≫ p = entry T 0 ≫ f)
    (d : Lifts p f a) :
    SmallReedyDisplay.Over (VerticalPath.proj (pullback.snd p (entry T 1 ≫ f))
      (targetSection p (transport p w ha) (transport_over p w ha))
      (targetSection p (entry T 1 ≫ d.val) (by rw [Category.assoc, d.property.1])))
      (𝟙 T) := by
  refine (VerticalPath.sectionEquiv _ _ _ _).symm
    ⟨pullback.lift (uniquenessPath p w d) (fst T verticalInterval) (uniqueness_over p w d),
      ?_, ?_, ?_⟩
  · simp only [pullback.lift_snd, Category.comp_id]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, targetSection, Category.id_comp,
        uniqueness_zero p w ha d]
    · simp only [Category.assoc, pullback.lift_snd, targetSection, Category.id_comp,
        verticalEndpoint_fst]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, targetSection, Category.id_comp,
        uniqueness_one]
    · simp only [Category.assoc, pullback.lift_snd, targetSection, Category.id_comp,
        verticalEndpoint_fst]

@[simp]
theorem uniquenessId_reads {f : interval ⊗ T ⟶ X} {a : T ⟶ E}
    (ha : a ≫ p = entry T 0 ≫ f) (d : Lifts p f a) :
    (VerticalPath.sectionEquiv _ _ _ _ (uniquenessId p w ha d)).val ≫
      pullback.fst p (entry T 1 ≫ f) = uniquenessPath p w d := by
  rw [uniquenessId, Equiv.apply_symm_apply]
  exact pullback.lift_fst _ _ _

theorem uniqueness_restrict {f : interval ⊗ T ⟶ X} {a : T ⟶ E} (d : Lifts p f a) (v : S ⟶ T) :
    uniquenessPath p w (f := (interval ◁ v) ≫ f) (a := v ≫ a)
      ⟨(interval ◁ v) ≫ d.val,
        by simp only [Category.assoc, d.property.1, entry_natural_assoc, d.property.2, and_self]⟩ =
          (v ▷ verticalInterval) ≫ uniquenessPath p w d := by
  simp only [uniquenessPath, curry_natural_left, comp_whiskerRight_assoc]

/-- The dependent arrow over the literal constant base arrow, with both
ends equal to the supplied value. -/
def identityLift (a : T ⟶ E) : Lifts p (snd interval T ≫ a ≫ p) a :=
  ⟨snd interval T ≫ a, by simp only [Category.assoc, entry_snd_assoc, and_self]⟩

/-- The reduced `evid-yon` evaluates the chosen contraction at the actual
constant lift. The path from transport at the identity to `a` is the
projection of this specified contraction. -/
def evidYonPath (a : T ⟶ E) : T ⊗ verticalInterval ⟶ E :=
  uniquenessPath p w (identityLift p a)

theorem evidYonPath_spec (a : T ⟶ E) :
    let ha : a ≫ p = entry T 0 ≫ snd interval T ≫ a ≫ p := by rw [entry_snd_assoc]
    verticalEndpoint T 0 ≫ evidYonPath p w a = transport p w ha ∧
      verticalEndpoint T 1 ≫ evidYonPath p w a = a ∧
        evidYonPath p w a ≫ p = fst T verticalInterval ≫ a ≫ p := by
  intro ha
  exact ⟨uniqueness_zero p w ha (identityLift p a),
    by rw [evidYonPath, uniqueness_one, identityLift, entry_snd_assoc],
    by rw [evidYonPath, uniqueness_over, entry_snd_assoc]⟩

/-- Apply the supplied section to the entire displayed representable lift. -/
def mappedLift {R : BisimplicialSet.{u}} {r : R ⟶ X} {φ : R ⟶ E} (hφ : φ ≫ p = r)
    (g : interval ⊗ T ⟶ R) : Lifts p (g ≫ r) (entry T 0 ≫ g ≫ φ) :=
  ⟨g ≫ φ, by simp only [Category.assoc, hφ, and_self]⟩

/-- Model the naturality leg of pointwise `yon-evid` when `g` represents
the chosen lift in the representable and `φ` represents the original
section. The start and end of the supplied lift may vary. -/
def yonEvidNaturalityPath {R : BisimplicialSet.{u}} {r : R ⟶ X} {φ : R ⟶ E} (hφ : φ ≫ p = r)
    (g : interval ⊗ T ⟶ R) : T ⊗ verticalInterval ⟶ E :=
  uniquenessPath p w (mappedLift p hφ g)

theorem yonEvidNaturalityPath_spec {R : BisimplicialSet.{u}} {r : R ⟶ X} {φ : R ⟶ E}
    (hφ : φ ≫ p = r) (g : interval ⊗ T ⟶ R) :
    let ha : (entry T 0 ≫ g ≫ φ) ≫ p = entry T 0 ≫ g ≫ r := by simp [Category.assoc, hφ]
    verticalEndpoint T 0 ≫ yonEvidNaturalityPath p w hφ g = transport p w ha ∧
      verticalEndpoint T 1 ≫ yonEvidNaturalityPath p w hφ g = entry T 1 ≫ g ≫ φ ∧
        yonEvidNaturalityPath p w hφ g ≫ p = fst T verticalInterval ≫ entry T 1 ≫ g ≫ r := by
  intro ha
  exact ⟨uniqueness_zero p w ha (mappedLift p hφ g), by
    rw [yonEvidNaturalityPath, uniqueness_one]
    rfl,
    by rw [yonEvidNaturalityPath, uniqueness_over]⟩

/-- The two operands of the source's pointwise concatenation. The first
uses the actual center of the representable witness; the second is the
image of the supplied left-unit path under the given section. The
hypotheses identify that center's endpoint with the source's chosen
composite when instantiating this result for RS17 §9. -/
theorem yonEvid_pointwise_legs {R : BisimplicialSet.{u}} {r : R ⟶ X}
    (wr : Witness (comparison r).π) {φ : R ⟶ E} (hφ : φ ≫ p = r)
    {f : interval ⊗ T ⟶ X} {mark target : T ⟶ R} (ha : mark ≫ r = entry T 0 ≫ f)
    (unitPath : T ⊗ verticalInterval ⟶ R)
    (h₀ : verticalEndpoint T 0 ≫ unitPath = transport r wr ha)
    (h₁ : verticalEndpoint T 1 ≫ unitPath = target)
    (hu : unitPath ≫ r = fst T verticalInterval ≫ entry T 1 ≫ f) :
    let h : (mark ≫ φ) ≫ p = entry T 0 ≫ f := by rw [Category.assoc, hφ, ha]
    let naturality := yonEvidNaturalityPath p w hφ (chosen r wr ha).val
    let apUnit := unitPath ≫ φ
    verticalEndpoint T 0 ≫ naturality = transport p w h ∧
      verticalEndpoint T 1 ≫ naturality = verticalEndpoint T 0 ≫ apUnit ∧
        verticalEndpoint T 1 ≫ apUnit = target ≫ φ ∧
          naturality ≫ p = fst T verticalInterval ≫ entry T 1 ≫ f ∧
            apUnit ≫ p = fst T verticalInterval ≫ entry T 1 ≫ f := by
  intro h naturality apUnit
  let g := chosen r wr ha
  have hg : g.val ≫ r = f := g.property.1
  have hm : entry T 0 ≫ g.val = mark := g.property.2
  obtain ⟨start, finish, over⟩ := yonEvidNaturalityPath_spec p w hφ g.val
  have eqArgs (h' : (entry T 0 ≫ g.val ≫ φ) ≫ p = entry T 0 ≫ g.val ≫ r) :
      arguments p (g.val ≫ r) (entry T 0 ≫ g.val ≫ φ) h' =
        arguments p f (mark ≫ φ) h := by
    apply (comparison p).hom_ext
    · simp only [arguments_fst, ← Category.assoc (entry T 0) g.val φ, hm]
    · rw [arguments_snd, arguments_snd, hg]
  refine ⟨start.trans ?_, ?_, ?_, ?_, ?_⟩
  · rw [transport, transport, eqArgs]
  · exact finish.trans (by
      change entry T 1 ≫ g.val ≫ φ = verticalEndpoint T 0 ≫ unitPath ≫ φ
      rw [← Category.assoc, ← Category.assoc, h₀, transport_eq])
  · change verticalEndpoint T 1 ≫ unitPath ≫ φ = target ≫ φ
    rw [← Category.assoc, h₁]
  · rw [show naturality = yonEvidNaturalityPath p w hφ g.val from rfl, over,
      ← Category.assoc (entry T 1) g.val r, Category.assoc (entry T 1), hg]
  · change (unitPath ≫ φ) ≫ p = _
    rw [Category.assoc, hφ, hu]

end
end RzkBridge.CovariantLiftContext
