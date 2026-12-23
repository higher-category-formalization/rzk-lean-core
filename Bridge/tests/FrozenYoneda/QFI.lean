import QFH
/-! What object-row tests reconstruct, what they do *not* reconstruct, and
which horizontal compatibility would suffice. The test family is allowed to
vary over an arbitrary parameter object. No C1 interpretation beyond QFH. -/
open CategoryTheory Limits Opposite CategoryTheory.MonoidalCategory
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QFI
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable section
/-- A parametrically natural action on the two open slots (a point of the
representable, and a test parameter). Over-base dependence is an equation
on the *actual* coefficient projection p. -/
@[ext] structure Action (A E X T : SSet.{u}) (p : E ⟶ X) (π : A ⟶ X) where
  act {K : SSet.{u}} (s : K ⟶ A) (k : K ⟶ T) : K ⟶ E
  over {K : SSet.{u}} (s : K ⟶ A) (k : K ⟶ T) : act s k ≫ p = s ≫ π
  natural {L K : SSet.{u}} (r : L ⟶ K) (s : K ⟶ A) (k : K ⟶ T) : act (r ≫ s) (r ≫ k) = r ≫ act s k

abbrev fst (A T : SSet.{u}) := CartesianMonoidalCategory.fst A T
abbrev snd (A T : SSet.{u}) := CartesianMonoidalCategory.snd A T
abbrev PairMap (A E X T : SSet.{u}) (p : E ⟶ X) (π : A ⟶ X) :=
  {g : A ⊗ T ⟶ E // g ≫ p = fst A T ≫ π}
def rowOf {A E X T : SSet.{u}} {p : E ⟶ X} {π : A ⟶ X} (d : Action A E X T p π) :
    PairMap A E X T p π := ⟨d.act (fst A T) (snd A T), d.over _ _⟩
def actOf {A E X T : SSet.{u}} {p : E ⟶ X} {π : A ⟶ X} (g : PairMap A E X T p π) :
    Action A E X T p π where
  act s k := CartesianMonoidalCategory.lift s k ≫ g.val
  over s k := by rw [Category.assoc,g.property,CartesianMonoidalCategory.lift_fst_assoc]
  natural r s k := by rw [← Category.assoc,CartesianMonoidalCategory.comp_lift]
theorem recover {A E X T : SSet.{u}} {p : E ⟶ X} {π : A ⟶ X} (d : Action A E X T p π)
    {K : SSet.{u}} (s : K ⟶ A) (k : K ⟶ T) :
    (actOf (rowOf d)).act s k = d.act s k := by
  have h := d.natural (CartesianMonoidalCategory.lift s k) (fst A T) (snd A T)
  simpa [actOf,rowOf,fst,snd] using h.symm
def parameterYoneda (A E X T : SSet.{u}) (p : E ⟶ X) (π : A ⟶ X) :
    Action A E X T p π ≃ PairMap A E X T p π where
  toFun := rowOf
  invFun := actOf
  left_inv d := by
    apply Action.ext
    funext K s k
    exact recover d s k
  right_inv g := by
    apply Subtype.ext
    change CartesianMonoidalCategory.lift (fst A T) (snd A T) ≫ g.val = _
    simp [fst,snd]

/-- This level of reconstruction requires a law for genuine horizontal
operators, not additional vertical simplicial tests. Given the exact row
maps and this law, assemble the original over-base global family. -/
structure Coherent {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (π : A ⟶ X) (T : SSet.{u}) where
  rows (d : SimplexCategoryᵒᵖ) : (A ⊗ verticalParameter T).obj d ⟶ E.obj d
  over (d : SimplexCategoryᵒᵖ) : rows d ≫ p.app d =
    (CartesianMonoidalCategory.fst A (verticalParameter T)).app d ≫ π.app d
  horizontal {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) : (A ⊗ verticalParameter T).map θ ≫ rows e = rows d ≫ E.map θ
noncomputable def assemble {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (π : A ⟶ X) (T : SSet.{u}) :
    Coherent p π T ≃ (T ⟶ verticalSliceMappingSpace p π) :=
  (Equiv.mk (fun d => (⟨⟨d.rows,fun _ _ θ => d.horizontal θ⟩,
    NatTrans.ext (funext (fun n => d.over n))⟩ :
      { g : A ⊗ verticalParameter T ⟶ E // g ≫ p = CartesianMonoidalCategory.fst A (verticalParameter T) ≫ π }))
    (fun g => ⟨g.val.app,fun d => NatTrans.congr_app g.property d,fun θ => g.val.naturality θ⟩)
    (fun d => by cases d; rfl) (fun g => by apply Subtype.ext; rfl)).trans (verticalSliceMappingSpaceHomEquiv p π T).symm

namespace Control
abbrev X := QFF.Control.X
abbrev a := QFF.Control.j 0
abbrev A := QFH.rep X a
abbrev π := QFH.π X a
/-- A constant horizontal coefficient with the two object labels of the
walking arrow. Every horizontal edge in D has equal endpoints. -/
abbrev D : BisimplicialSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (QFH.row X 0)
abbrev E := X ⊗ D
abbrev p := CartesianMonoidalCategory.fst X D
abbrev label : QFH.row A 0 ⟶ QFH.row D 0 := π.app (op ⦋0⦌)
abbrev rowsec : QFH.row A 0 ⟶ QFH.row E 0 :=
  CartesianMonoidalCategory.lift (π.app (op ⦋0⦌)) label
theorem over : rowsec ≫ p.app (op ⦋0⦌) = π.app (op ⦋0⦌) :=
  CartesianMonoidalCategory.lift_fst _ _
/-- The edge 0→1 in the undercategory is the horizontal two-simplex 001 of
the original X. Its projection forgets the initial 0, retaining 01. -/
def tri : (QFH.row X 2).obj (op ⦋0⦌) :=
  (X.σ (0 : Fin 2)).app _ (SSet.stdSimplex.objMk (OrderHom.id : Fin 2 →o Fin 2))
noncomputable def walk : (QFH.row A 1).obj (op ⦋0⦌) :=
  (covariantRepresentableObjEquiv X a 1 _).symm ⟨tri,by
    apply SSet.stdSimplex.obj₀Equiv.injective
    rfl⟩
theorem projectedWalk : (π.app (op ⦋1⦌)).app (op ⦋0⦌) walk =
    SSet.stdSimplex.objMk (OrderHom.id : Fin 2 →o Fin 2) := by
  rw [covariantRepresentableProjection_objEquiv,walk,Equiv.apply_symm_apply]
  rfl
/-- No map to the constant row of labels has this object function. -/
theorem noLabel (G : A ⟶ D) (h : G.app (op ⦋0⦌) = label) : False := by
  let w := walk
  have comm (j : Fin 2) :
      (A.δ j ≫ label).app (op ⦋0⦌) w = (G.app (op ⦋1⦌)).app (op ⦋0⦌) w := by
    have c : A.δ j ≫ G.app (op ⦋0⦌) = G.app (op ⦋1⦌) ≫ D.δ j := G.naturality _
    rw [← h,c]
    rfl
  have e := (comm 1).trans (comm 0).symm
  change (A.δ 1 ≫ π.app _).app _ w = (A.δ 0 ≫ π.app _).app _ w at e
  have c (j : Fin 2) : A.δ j ≫ π.app (op ⦋0⦌) = π.app (op ⦋1⦌) ≫ X.δ j := π.naturality _
  rw [c,c] at e
  change (X.δ (1 : Fin 2)).app _ ((π.app (op ⦋1⦌)).app _ walk) =
    (X.δ (0 : Fin 2)).app _ ((π.app (op ⦋1⦌)).app _ walk) at e
  rw [projectedWalk] at e
  have h01 : (0 : Fin 2) = 1 := congrArg SSet.stdSimplex.obj₀Equiv e
  exact (by decide : (0 : Fin 2) ≠ 1) h01
theorem noExtension : ¬ ∃ G : A ⟶ E, G.app (op ⦋0⦌) = rowsec := by
  rintro ⟨G,h⟩
  apply noLabel (G ≫ CartesianMonoidalCategory.snd X D)
  change G.app _ ≫ _ = _
  rw [h]
  exact CartesianMonoidalCategory.lift_snd _ _

/-- The failure is about *this section*, not absence of every section:
take the constant label a for an actual over-base transformation. -/
def goodLabel : A ⟶ D where
  app _ := SSet.const a
  naturality _ _ _ := by rw [SSet.comp_const]; exact (Category.comp_id _).symm
def good : A ⟶ E := CartesianMonoidalCategory.lift π goodLabel
theorem good_over : good ≫ p = π := CartesianMonoidalCategory.lift_fst _ _
abbrev T := (Δ[0] : SSet.{0})
def sample : A ⟶ verticalParameter T where
  app d := SSet.stdSimplex.isTerminalObj₀.from (A.obj d)
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
def badRow : PairMap (QFH.row A 0) (QFH.row E 0) (QFH.row X 0) T
    (p.app (op ⦋0⦌)) (π.app (op ⦋0⦌)) :=
  ⟨fst _ T ≫ rowsec,by rw [Category.assoc,over]⟩
def badAction : Action (QFH.row A 0) (QFH.row E 0) (QFH.row X 0) T
    (p.app (op ⦋0⦌)) (π.app (op ⦋0⦌)) := actOf badRow
theorem noCoherent : ¬ ∃ C : Coherent p π T, C.rows (op ⦋0⦌) = (rowOf badAction).val := by
  rintro ⟨C,h⟩
  let F : A ⊗ verticalParameter T ⟶ E := ⟨C.rows,fun _ _ θ => C.horizontal θ⟩
  apply noExtension
  refine ⟨CartesianMonoidalCategory.lift (𝟙 A) sample ≫ F,?_⟩
  have he : rowOf badAction = badRow := (parameterYoneda _ _ _ _ _ _).right_inv badRow
  rw [he] at h
  change (CartesianMonoidalCategory.lift (𝟙 A) sample).app _ ≫ C.rows _ = _
  rw [h]
  change _ ≫ (CartesianMonoidalCategory.fst A (verticalParameter T)).app (op ⦋0⦌) ≫ rowsec = _
  rw [← Category.assoc,← NatTrans.comp_app,CartesianMonoidalCategory.lift_fst]
  exact Category.id_comp _

end Control
#print axioms QFI.recover
#print axioms QFI.parameterYoneda
#print axioms QFI.assemble
#print axioms QFI.Control.over
#print axioms QFI.Control.projectedWalk
#print axioms QFI.Control.noLabel
#print axioms QFI.Control.noExtension
#print axioms QFI.Control.good_over
#print axioms QFI.Control.noCoherent
end
end QFI
