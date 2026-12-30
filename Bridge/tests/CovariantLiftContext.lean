import RzkBridge.CovariantLiftContext
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed MorphismProperty
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.CompleteSegalSpaces RzkBridge RzkBridge.CovariantLiftContext
open scoped Simplicial

namespace CovariantLiftContextTest

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A pointwise monotone operation on the two coordinates of the actual
horizontal square, applied to the vertices of each simplex. -/
def squareSimplexMap {n : ℕ} (f : Fin 2 → Fin 2 → Fin (n + 1))
    (hf : ∀ {a a' b b'}, a ≤ a' → b ≤ b' → f a b ≤ f a' b') :
    (Δ[1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ Δ[n] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm <| SimplexCategory.Hom.mk
    ⟨fun k => f ((SSet.stdSimplex.objEquiv x.1).toOrderHom k)
      ((SSet.stdSimplex.objEquiv x.2).toOrderHom k),
      fun _ _ hij => hf ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hij)
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hij)⟩
  naturality := by
    intro m m' g
    apply ConcreteCategory.hom_ext
    rintro ⟨a,b⟩
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext k
    rfl

namespace Sphere

private abbrev bnd := (SSet.boundary.{0} 2).ι
private abbrev collapse : (∂Δ[2] : SSet.{0}) ⟶ Δ[0] :=
  SSet.stdSimplex.isTerminalObj₀.from _
private abbrev sphere := pushout bnd collapse

abbrev E : BisimplicialSet.{0} := verticallyDiscrete.obj sphere
abbrev p : E ⟶ vertexObject := vertexObjectIsTerminal.from _

private lemma boundary_low (d : ℕ) (hd : d < 2) (s : (Δ[2] : SSet.{0}) _⦋d⦌) :
    s ∈ (SSet.boundary 2).obj _ := by
  rw [SSet.mem_boundary_iff_notMem_range]
  by_contra! h
  have hc := Fintype.card_le_of_surjective s h
  simp only [Fintype.card_fin] at hc
  omega

private theorem low (d : ℕ) (hd : d < 2) : Subsingleton (sphere.obj (op ⦋d⦌)) := by
  let po := (IsPushout.of_hasPushout bnd collapse).app (op ⦋d⦌)
  have : Epi (bnd.app (op ⦋d⦌)) :=
    (epi_iff_surjective _).2 fun s => ⟨⟨s, boundary_low d hd s⟩, rfl⟩
  let : Epi ((pushout.inr bnd collapse).app (op ⦋d⦌)) := po.epi_inr_of_epi
  let hs := (epi_iff_surjective ((pushout.inr bnd collapse).app (op ⦋d⦌))).1 inferInstance
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  have eq : a = b := SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact congrArg ((pushout.inr bnd collapse).app (op ⦋d⦌)) eq

theorem low_rows (m n : ℕ) (h : m < 2) :
    Nonempty ((E.obj (op ⦋m⦌)).obj (op ⦋n⦌)) ∧
      Subsingleton ((E.obj (op ⦋m⦌)).obj (op ⦋n⦌)) :=
  ⟨⟨(pushout.inr bnd collapse).app (op ⦋m⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _))⟩, low m h⟩

private def top : (Δ[2] : SSet.{0}) _⦋2⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)

private theorem top_surj : Function.Surjective top := fun i => ⟨i, rfl⟩

private theorem separate_top (s : (Δ[0] : SSet.{0}) _⦋2⦌) :
    (pushout.inl bnd collapse).app (op ⦋2⦌) top ≠
      (pushout.inr bnd collapse).app (op ⦋2⦌) s := by
  let v := op ⦋2⦌
  let po := (IsPushout.of_hasPushout bnd collapse).app v
  let a : (Δ[2] : SSet.{0}).obj v ⟶ Bool := ↾fun x => decide (Function.Surjective x)
  let b : (Δ[0] : SSet.{0}).obj v ⟶ Bool := ↾fun _ => false
  have ab : bnd.app v ≫ a = collapse.app v ≫ b := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range x.val).1 x.property
    have hn : ¬ Function.Surjective x.val := fun hs => hi (hs i)
    change decide (Function.Surjective x.val) = false
    simp [hn]
  intro h
  have h₁ := ConcreteCategory.congr_hom (po.inl_desc a b ab) top
  have h₂ := ConcreteCategory.congr_hom (po.inr_desc a b ab) s
  exact (by decide : true ≠ false) ((decide_eq_true top_surj).symm.trans (h₁.symm.trans
    ((congrArg (po.desc a b ab) h).trans h₂)))

private def addition : interval.{0} ⊗ interval.{0} ⟶ verticallyDiscrete.obj (Δ[2] : SSet.{0}) :=
  verticallyDiscrete.map (squareSimplexMap (fun i j => ⟨i.val + j.val, by omega⟩) (by
    intro a a' b b' h k
    exact Nat.add_le_add h k))

private def moving : interval.{0} ⊗ interval.{0} ⟶ E :=
  addition ≫ verticallyDiscrete.map (pushout.inl bnd collapse)

private def constant : interval.{0} ⊗ interval.{0} ⟶ E :=
  vertexObjectIsTerminal.from _ ≫ verticallyDiscrete.map (pushout.inr bnd collapse)

private def firstEdge : (Δ[1] : SSet.{0}) _⦋2⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨![0,1,1], by decide⟩)

private def secondEdge : (Δ[1] : SSet.{0}) _⦋2⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨![0,0,1], by decide⟩)

private abbrev C : BisimplicialSet.{0} := interval ⊗ interval

private def testCell : (C.obj (op ⦋2⦌)).obj (op ⦋0⦌) := (firstEdge, secondEdge)

private def probe (g : C ⟶ E) := (g.app (op ⦋2⦌)).app (op ⦋0⦌) testCell

private theorem different_at_probe : probe moving ≠ probe constant := by
  intro cell
  have ht : ((addition.app (op ⦋2⦌)).app (op ⦋0⦌)) (firstEdge,secondEdge) = top := by
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i <;> rfl
  change (pushout.inl bnd collapse).app (op ⦋2⦌)
      (((addition.app (op ⦋2⦌)).app (op ⦋0⦌)) (firstEdge,secondEdge)) =
    (pushout.inr bnd collapse).app (op ⦋2⦌) _ at cell
  rw [ht] at cell
  exact separate_top _ cell

private theorem same_start : entry interval 0 ≫ moving = entry interval 0 ≫ constant := by
  ext m n : 2
  apply ConcreteCategory.hom_ext
  intro x
  let s := ((entry interval 0 ≫ addition).app m).app n x
  have hs : s ∈ (SSet.boundary 2).obj m := by
    induction m using Opposite.rec with | op m => _
    induction m using SimplexCategory.rec with | _ d => _
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨2, ?_⟩
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change 0 + ((SSet.stdSimplex.objEquiv x).toOrderHom j).val = 2 at hv
    have hlt := ((SSet.stdSimplex.objEquiv x).toOrderHom j).isLt
    change ((SSet.stdSimplex.objEquiv x).toOrderHom j).val < 2 at hlt
    omega
  have hp := types_congr_hom (NatTrans.congr_app (pushout.condition (f := bnd) (g := collapse)) m)
    (show (∂Δ[2] : SSet.{0}).obj m from ⟨s,hs⟩)
  change (pushout.inl bnd collapse).app m s = (pushout.inr bnd collapse).app m _
  exact hp.trans (congrArg ((pushout.inr bnd collapse).app m)
    (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- The same fixed source has two distinct lifts over a genuinely
horizontal context, although every horizontal vertex and edge agrees. -/
theorem distinguish_lifts :
    ∃ a : interval.{0} ⟶ E,
      ∃ l₁ l₂ : Lifts p (vertexObjectIsTerminal.from _) a, l₁.val ≠ l₂.val :=
  ⟨entry interval 0 ≫ moving,
    ⟨moving, vertexObjectIsTerminal.hom_ext _ _, rfl⟩,
    ⟨constant, vertexObjectIsTerminal.hom_ext _ _, same_start.symm⟩, fun eq =>
        different_at_probe (congrArg probe eq)⟩

private theorem probe_static (H : C ⊗ verticalInterval ⟶ E) :
    probe (verticalEndpoint C 0 ≫ H) = probe (verticalEndpoint C 1 ≫ H) := by
  let t : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have h₀ := types_congr_hom ((H.app (op ⦋2⦌)).naturality (SimplexCategory.δ (1 : Fin 2)).op)
    (testCell, t)
  have h₁ := types_congr_hom ((H.app (op ⦋2⦌)).naturality (SimplexCategory.δ (0 : Fin 2)).op)
    (testCell, t)
  have z₀ : ((C ⊗ verticalInterval).obj (op ⦋2⦌)).map
      (SimplexCategory.δ (1 : Fin 2)).op (testCell, t) =
        ((verticalEndpoint C 0).app (op ⦋2⦌)).app (op ⦋0⦌) testCell := by
    apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.obj₀Equiv.injective
      rfl
  have z₁ : ((C ⊗ verticalInterval).obj (op ⦋2⦌)).map
      (SimplexCategory.δ (0 : Fin 2)).op (testCell, t) =
        ((verticalEndpoint C 1).app (op ⦋2⦌)).app (op ⦋0⦌) testCell := by
    apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.obj₀Equiv.injective
      rfl
  let μ := (H.app (op ⦋2⦌)).app (op ⦋0⦌)
  change μ (((C ⊗ verticalInterval).obj (op ⦋2⦌)).map
    (SimplexCategory.δ (1 : Fin 2)).op (testCell, t)) = _ at h₀
  change μ (((C ⊗ verticalInterval).obj (op ⦋2⦌)).map
    (SimplexCategory.δ (0 : Fin 2)).op (testCell, t)) = _ at h₁
  rw [z₀] at h₀
  rw [z₁] at h₁
  exact h₀.trans h₁.symm

private theorem probe_agrees_with_center (w : Witness (comparison p).π) {a : interval.{0} ⟶ E}
    (d : Lifts p (vertexObjectIsTerminal.from _) a) :
    probe d.val = probe (chosen p w (f := vertexObjectIsTerminal.from _) (a := a)
      (vertexObjectIsTerminal.hom_ext _ _)).val := by
  let A := (ihom interval.{0}).obj E
  let h : interval.{0} ⊗ verticalInterval ⟶ A := (curry d.val ▷ verticalInterval) ≫ w.contraction
  let H : C ⊗ verticalInterval ⟶ E := (α_ interval interval verticalInterval).hom ≫ uncurry h
  have ev (i : Fin 2) : verticalEndpoint C i ≫ H = uncurry (verticalEndpoint interval i ≫ h) := by
    change verticalEndpoint C i ≫ (α_ interval interval verticalInterval).hom ≫ uncurry h = _
    rw [← Category.assoc, uncurry_natural_left]
    rfl
  have hz : verticalEndpoint A 0 ≫ w.contraction = (comparison p).π ≫ w.center :=
    w.contraction_zero
  have ho : verticalEndpoint A 1 ≫ w.contraction = 𝟙 A := w.contraction_one
  have hc := ((liftEquiv p (vertexObjectIsTerminal.hom_ext _ _) :
    {g // g ≫ (comparison p).π =
      arguments p (vertexObjectIsTerminal.from _) a (vertexObjectIsTerminal.hom_ext _ _)} ≃
        Lifts p (vertexObjectIsTerminal.from _) a).symm d).property
  rw [liftEquiv_symm_val] at hc
  have h0 : verticalEndpoint C 0 ≫ H = (chosen p w (f := vertexObjectIsTerminal.from _) (a := a)
      (vertexObjectIsTerminal.hom_ext _ _)).val := by
    rw [ev]
    change uncurry (verticalEndpoint interval 0 ≫ (curry d.val ▷ verticalInterval) ≫
      w.contraction) = _
    rw [verticalEndpoint_whiskerRight_assoc, hz, reassoc_of% hc, chosen, liftEquiv_val]
  have h1 : verticalEndpoint C 1 ≫ H = d.val := by
    rw [ev]
    change uncurry (verticalEndpoint interval 1 ≫ (curry d.val ▷ verticalInterval) ≫
      w.contraction) = _
    rw [verticalEndpoint_whiskerRight_assoc, ho, Category.comp_id, uncurry_curry]
  have hh := probe_static H
  rw [h0, h1] at hh
  exact hh.symm

/-- Even a supplied contraction is impossible: its vertical endpoints must
have the same value on the very horizontal 2-cell where the lifts differ. -/
theorem no_covariance_witness : IsEmpty (Witness (comparison p).π) := by
  refine ⟨fun w => ?_⟩
  let a := entry interval 0 ≫ moving
  let b := vertexObjectIsTerminal.from (interval.{0} ⊗ interval)
  let d₁ : Lifts p b a := ⟨moving, vertexObjectIsTerminal.hom_ext _ _, rfl⟩
  let d₂ : Lifts p b a := ⟨constant, vertexObjectIsTerminal.hom_ext _ _, same_start.symm⟩
  exact different_at_probe ((probe_agrees_with_center w d₁).trans
    (probe_agrees_with_center w d₂).symm)

end Sphere

namespace Moving

open SSet

private abbrev D := (Δ[1] : SSet.{0})
private abbrev A := coherentIso.{0} ⨯ D
private abbrev X := coherentNerve.obj D
private abbrev Y := coherentNerve.obj A
private abbrev p : Y ⟶ X := coherentNerve.map (Limits.prod.snd : A ⟶ D)

private def realization {K B : SSet.{0}} :
    (K ⟶ B) ≃ (verticallyDiscrete.obj K ⟶ coherentNerve.obj B) where
  toFun f := (verticallyDiscreteAdjRowZero.homEquiv _ _).symm
    (f ≫ (coherentNerveCompRowZeroIso.app B).inv)
  invFun f := verticallyDiscreteAdjRowZero.homEquiv _ _ f ≫ (coherentNerveCompRowZeroIso.app B).hom
  left_inv f := by
    let e := verticallyDiscreteAdjRowZero.homEquiv K (coherentNerve.obj B)
    let j := coherentNerveCompRowZeroIso.app B
    change e (e.symm (f ≫ j.inv)) ≫ j.hom = f
    rw [e.apply_symm_apply, Category.assoc, j.inv_hom_id]
    exact Category.comp_id f
  right_inv f := by simp

private theorem realization_pre {K L B : SSet.{0}} (i : K ⟶ L) (g : L ⟶ B) :
    verticallyDiscrete.map i ≫ realization g = realization (i ≫ g) := by
  change _ ≫ (verticallyDiscreteAdjRowZero.homEquiv _ _).symm (g ≫ _) =
    (verticallyDiscreteAdjRowZero.homEquiv _ _).symm ((i ≫ g) ≫ _)
  simpa only [Category.assoc] using
    (verticallyDiscreteAdjRowZero.homEquiv_naturality_left_symm i
      (g ≫ (coherentNerveCompRowZeroIso.app B).inv)).symm

private theorem realization_post {K A B : SSet.{0}} (g : K ⟶ A) (b : A ⟶ B) :
    realization g ≫ coherentNerve.map b = realization (g ≫ b) := by
  change (verticallyDiscreteAdjRowZero.homEquiv _ _).symm (g ≫ _) ≫ coherentNerve.map b =
    (verticallyDiscreteAdjRowZero.homEquiv _ _).symm ((g ≫ b) ≫ _)
  rw [← Adjunction.homEquiv_naturality_right_symm, Category.assoc, Category.assoc]
  exact congrArg (fun t => (verticallyDiscreteAdjRowZero.homEquiv _ _).symm (g ≫ t))
    (coherentNerveCompRowZeroIso.inv.naturality b).symm

private def side (i : Fin 2) : D ⟶ D ⊗ D :=
  lift (SSet.stdSimplex.isTerminalObj₀.from D ≫
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) (𝟙 D)

private theorem side_model (i : Fin 2) : entry interval i = verticallyDiscrete.map (side i) := by
  apply CartesianMonoidalCategory.hom_ext
  · change vertexObjectIsTerminal.from interval ≫ endpoint i =
      verticallyDiscrete.map (SSet.stdSimplex.isTerminalObj₀.from D ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
    rw [Functor.map_comp]
    exact congrArg (· ≫ endpoint i) (vertexObjectIsTerminal.hom_ext _ _)
  · rfl

private def prism : D ⊗ D ⟶ D := squareSimplexMap min (fun h k => min_le_min h k)

private def label (switch : Bool) : D ⊗ D ⟶ coherentIso :=
  (coherentIso.homEquivVertices _).symm fun z =>
    if switch && (stdSimplex.obj₀Equiv z.1 == 1) then WalkingIso.one else WalkingIso.zero

private def exposed (switch : Bool) : interval.{0} ⊗ interval ⟶ Y :=
  realization (Limits.prod.lift (label switch) prism)

private def arrow : interval.{0} ⊗ interval ⟶ X := realization prism

private def input : interval.{0} ⟶ Y := entry interval 0 ≫ exposed false

private theorem exposed_over (i : Bool) : exposed i ≫ p = arrow := by
  rw [exposed, p, realization_post, Limits.prod.lift_snd, arrow]

private theorem exposed_start (i : Bool) : entry interval 0 ≫ exposed i = input := by
  rw [input, exposed, exposed, side_model, realization_pre, realization_pre]
  congr 1
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, Limits.prod.lift_fst]
    apply (coherentIso.homEquivVertices _).injective
    funext z
    simp only [coherentIso.homEquivVertices_comp_apply, label, Equiv.apply_symm_apply]
    cases i <;> rfl
  · simp only [Category.assoc, Limits.prod.lift_snd]

private theorem ends_differ :
    entry interval 1 ≫ exposed false ≠ entry interval 1 ≫ exposed true := by
  intro eq
  rw [exposed, exposed, side_model, realization_pre, realization_pre] at eq
  have labels := congrArg (· ≫ Limits.prod.fst) (realization.injective eq)
  simp only [Category.assoc, Limits.prod.lift_fst] at labels
  have diff := congrArg (fun h => coherentIso.homEquivVertices D h
    (stdSimplex.obj₀Equiv.symm 1)) labels
  simp only [coherentIso.homEquivVertices_comp_apply, label, Equiv.apply_symm_apply] at diff
  exact Bool.false_ne_true (congrArg WalkingIso.equivBool diff)

private theorem arrow_moves : entry interval 0 ≫ arrow ≠ entry interval 1 ≫ arrow := by
  intro eq
  rw [arrow, side_model, side_model, realization_pre, realization_pre] at eq
  have d := ConcreteCategory.congr_hom (NatTrans.congr_app (realization.injective eq) (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 1)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg stdSimplex.obj₀Equiv d)

private theorem p_trivial : IsReedyTrivialFibration p := by
  apply coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms
  exact (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
    coherentIso.rlp_terminal_from

private def witness : Witness (comparison p).π :=
  Witness.ofReedyTrivial (comparison_of_trivial p p_trivial)

private theorem input_over : input ≫ p = entry interval 0 ≫ arrow := by
  rw [input, Category.assoc, exposed_over]

private def candidate (i : Bool) : Lifts p arrow input :=
  ⟨exposed i, exposed_over i, exposed_start i⟩

/-- At least one of the two strict lifts forces a nonstationary vertical
comparison to the same chosen center. Its target moves horizontally. -/
theorem nonstationary :
    ∃ d : Lifts p arrow input,
      verticalEndpoint interval 0 ≫ uniquenessPath p witness d ≠
        verticalEndpoint interval 1 ≫ uniquenessPath p witness d ∧
      uniquenessPath p witness d ≫ p = fst interval verticalInterval ≫ entry interval 1 ≫ arrow ∧
      entry interval 0 ≫ arrow ≠ entry interval 1 ≫ arrow := by
  have h (i : Bool) :
      verticalEndpoint interval 0 ≫ uniquenessPath p witness (candidate i) =
        transport p witness input_over :=
    uniqueness_zero p witness input_over (candidate i)
  by_cases h₀ : verticalEndpoint interval 0 ≫ uniquenessPath p witness (candidate false) =
      verticalEndpoint interval 1 ≫ uniquenessPath p witness (candidate false)
  · refine ⟨candidate true, ?_, uniqueness_over p witness (candidate true), arrow_moves⟩
    intro h₁
    apply ends_differ
    exact (uniqueness_one p witness (candidate false)).symm.trans
      (h₀.symm.trans ((h false).trans ((h true).symm.trans
        (h₁.trans (uniqueness_one p witness (candidate true))))))
  · exact ⟨candidate false, h₀, uniqueness_over p witness (candidate false), arrow_moves⟩

/-- A single comparison restricts to its original two moving lifts on each
vertical simplex of the enlarged context. -/
example (d : Lifts p arrow input) :
    let v := fst interval verticalInterval
    uniquenessPath p witness (f := (interval ◁ v) ≫ arrow) (a := v ≫ input)
      ⟨(interval ◁ v) ≫ d.val, by simp only [Category.assoc, d.property.1, entry_natural_assoc, d.property.2, and_self]⟩ =
      (v ▷ verticalInterval) ≫ uniquenessPath p witness d :=
  uniqueness_restrict p witness d _

private def sectionMap : X ⟶ Y := coherentNerve.map
  (Limits.prod.lift (SSet.const coherentIso.x₀) (𝟙 D))

private theorem section_over : sectionMap ≫ p = 𝟙 X := by
  rw [sectionMap, p, ← coherentNerve.map_comp, Limits.prod.lift_snd, coherentNerve.map_id]

private def representableWitness : Witness (comparison (𝟙 X)).π :=
  Witness.ofReedyTrivial (comparison_of_trivial _ <|
    (isReedyTrivialFibration_iff_rlp_monomorphisms _).2 fun _ _ _ _ => inferInstance)

private def start : interval.{0} ⟶ X := entry interval 0 ≫ arrow
private def finish : interval.{0} ⟶ X := entry interval 1 ≫ arrow

private theorem start_over : start ≫ 𝟙 X = entry interval 0 ≫ arrow := Category.comp_id _

private theorem represented_finish :
    transport (𝟙 X) representableWitness start_over = finish := by
  simpa only [Category.comp_id, finish] using transport_over (𝟙 X) representableWitness start_over

/-- The literal moving prefix in the walking arrow admits the supplied
constant left-unit path. Its image starts at the endpoint of the actual
representable lift, over the same moving target throughout. -/
theorem pointwise_paths :
    let n := yonEvidNaturalityPath p witness section_over
      (chosen _ representableWitness start_over).val
    let u := fst interval verticalInterval ≫ finish
    verticalEndpoint interval 1 ≫ n = verticalEndpoint interval 0 ≫ u ≫ sectionMap ∧
      verticalEndpoint interval 1 ≫ u ≫ sectionMap = finish ≫ sectionMap ∧
      n ≫ p = fst interval verticalInterval ≫ finish := by
  have h := yonEvid_pointwise_legs p witness representableWitness section_over start_over
    (target := finish) (fst interval verticalInterval ≫ finish)
    (by rw [verticalEndpoint_fst_assoc, represented_finish])
    (by rw [verticalEndpoint_fst_assoc]) (Category.comp_id _)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The reduced right law uses the actual constant lift, at the moving
input section in this model. -/
theorem identity_path :
    verticalEndpoint interval 1 ≫ evidYonPath p witness input = input ∧
      evidYonPath p witness input ≫ p = fst interval verticalInterval ≫ input ≫ p :=
  (evidYonPath_spec p witness input).2

end Moving

end
end CovariantLiftContextTest

#print axioms CovariantLiftContextTest.Sphere.no_covariance_witness
#print axioms CovariantLiftContextTest.Moving.nonstationary
#print axioms CovariantLiftContextTest.Moving.pointwise_paths
#print axioms CovariantLiftContextTest.Moving.identity_path
