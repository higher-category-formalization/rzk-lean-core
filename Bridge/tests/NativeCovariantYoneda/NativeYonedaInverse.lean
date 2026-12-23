import NativeYoneda
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-! The space of strict right inverses of the *actual* analytic Yoneda evaluation.
The relative lifting statement allows families of choices on any subcomplex to
be extended, not merely one global unparameterized section. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Families of strict lifts of any fixed diagram along a trivial Kan fibration
extend across all subcomplexes of the parameter. -/
theorem strictLiftSpace_rlp {B X Y : SSet.{u}} (e : X ⟶ Y)
    (he : (monomorphisms SSet.{u}).rlp e) (g : B ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (terminal.from (sectionSpace e g)) := by
  intro K L i hi
  let : Mono i := hi
  constructor
  intro h z _
  let f := sectionSpaceHomEquiv e g K h
  have sq : CommSq f.val (B ◁ i) e (fst B L ≫ g) := by
    constructor
    rw [← Category.assoc, whiskerLeft_fst]
    exact f.property
  have : Mono (B ◁ i) := by
    constructor
    intro T v w eq
    apply CartesianMonoidalCategory.hom_ext
    · have hfst := congrArg (· ≫ fst B L) eq
      simpa only [Category.assoc, whiskerLeft_fst] using hfst
    · apply (cancel_mono i).1
      have hsnd := congrArg (· ≫ snd B L) eq
      simpa only [Category.assoc, whiskerLeft_snd] using hsnd
  let : HasLiftingProperty (B ◁ i) e := he (B ◁ i) (inferInstanceAs (Mono (B ◁ i)))
  let liftSection := (sectionSpaceHomEquiv e g L).symm ⟨sq.lift, sq.fac_right⟩
  refine ⟨⟨liftSection, ?_, terminalIsTerminal.hom_ext _ _⟩⟩
  apply (sectionSpaceHomEquiv e g K).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter]
  change B ◁ i ≫ ((sectionSpaceHomEquiv e g L) ((sectionSpaceHomEquiv e g L).symm _)).val = f.val
  rw [Equiv.apply_symm_apply]
  exact sq.fac_left

variable {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X)

noncomputable abbrev inverseChoices :=
  sectionSpace (covariantYonedaEvaluation p a) (𝟙 _)

/-- In particular, the whole strict inverse-choice space, not only one chosen
section, is simplicially contractible (in fact trivial Kan over a point). -/
theorem inverseChoices_rlp (hp : IsReedyLeftFibration p) :
    (monomorphisms SSet.{u}).rlp (terminal.from (inverseChoices p a)) :=
  strictLiftSpace_rlp _ (evaluation_rlp p hp a) _

theorem inverseChoices_spaces (hp : IsReedyLeftFibration p) :
    IsIso (toKanHomotopyCategory.map (terminal.from (inverseChoices p a))) :=
  isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (SSet.categoricalEquivalence_of_rlp_monomorphisms (inverseChoices_rlp p a hp))

/-- One strict right inverse and an explicit coherent left-inverse homotopy
over the target fiber, with its two endpoints and projection fixed. -/
theorem evaluation_coherentInverse (hp : IsReedyLeftFibration p) :
    let e := covariantYonedaEvaluation p a
    ∃ (s : _ ⟶ _) (H : _ ⊗ SSet.coherentIso.{u} ⟶ _), s ≫ e = 𝟙 _ ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = e ≫ s ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 _ ∧ H ≫ e = fst _ _ ≫ e :=
  SSet.exists_coherentSection_of_rlp_monomorphisms (evaluation_rlp p hp a)

/-- Any supplied strict right inverse admits the left triangle over the *same*
fiber; the right inverse from the existence theorem is not mandatory. -/
theorem anySection_triangle (hp : IsReedyLeftFibration p)
    (s : _ ⟶ _) (hs : s ≫ covariantYonedaEvaluation p a = 𝟙 _) :
    let e := covariantYonedaEvaluation p a
    ∃ H : _ ⊗ SSet.coherentIso.{u} ⟶ _,
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = e ≫ s ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 _ ∧ H ≫ e = fst _ _ ≫ e := by
  dsimp only
  apply SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms (evaluation_rlp p hp a)
  · rw [Category.assoc, hs, Category.comp_id]
  · exact Category.id_comp _

namespace Control
/-- Contractible is not synonymous with strictly singleton: the arrow groupoid
over a point has two different strict lift vertices. -/
abbrev B := (Δ[0] : SSet.{0})
abbrev C := sectionSpace (terminal.from SSet.coherentIso.{0}) (terminal.from B)
noncomputable def point (z : SSet.coherentIso.{0} _⦋0⦌) : B ⟶ C :=
  (sectionSpaceHomEquiv _ _ B).symm ⟨SSet.const z, terminalIsTerminal.hom_ext _ _⟩

theorem contractible : (monomorphisms SSet.{0}).rlp (terminal.from C) :=
  strictLiftSpace_rlp _ SSet.coherentIso.rlp_terminal_from _
theorem distinct : point SSet.coherentIso.x₀ ≠ point SSet.coherentIso.x₁ := by
  intro eq
  have hh := congrArg (fun h => ((sectionSpaceHomEquiv _ _ B) h).val) eq
  simp only [point, Equiv.apply_symm_apply] at hh
  let v : B _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let t : (B ⊗ B) _⦋0⦌ := (v,v)
  have hz := ConcreteCategory.congr_hom (NatTrans.congr_app hh _) t
  have bad : SSet.coherentIso.x₀.{0} = SSet.coherentIso.x₁ := by
    simpa [SSet.const] using hz
  exact Bool.false_ne_true (congrArg (fun z : SSet.coherentIso.{0} _⦋0⦌ =>
    WalkingIso.equivBool (z.obj 0)) bad)
end Control
end
end NativeYoneda

#print axioms NativeYoneda.strictLiftSpace_rlp
#print axioms NativeYoneda.inverseChoices_rlp
#print axioms NativeYoneda.inverseChoices_spaces
#print axioms NativeYoneda.evaluation_coherentInverse
#print axioms NativeYoneda.anySection_triangle
#print axioms NativeYoneda.Control.contractible
#print axioms NativeYoneda.Control.distinct
