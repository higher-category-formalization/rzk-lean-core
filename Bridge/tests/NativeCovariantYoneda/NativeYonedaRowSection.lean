import NativeYonedaVerticalZero
import LeanFormalizations.CompleteSegalSpaces.RowZeroLocalEquivalence
open CategoryTheory Limits Opposite MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem stdSection_apex (n : ℕ) :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[n] ≫ pointFatJoinStdSection n = pointFatJoinPoint Δ[n] := by
  rw [← pointFatJoinComparison_onPoint, Category.assoc, ← ι₀_pointFatJoinStdDeformation,
    ← SSet.ι₀_comp_assoc, pointFatJoinStdDeformation_onPoint, ← Category.assoc,
    SSet.ι₀_fst, Category.id_comp]

def secUnder (n : ℕ) : (simplicialJoinUnderLeft pt).obj (Δ[n] : SSet.{u}) ⟶ pointFatJoinUnderLeft.obj Δ[n] :=
  Under.homMk (pointFatJoinStdSection n) (stdSection_apex n)
theorem secUnder_comp (n : ℕ) :
    secUnder.{u} n ≫ η.app Δ[n] = 𝟙 _ := by
  apply Under.UnderMorphism.ext; exact pointFatJoinStdSection_comp n

def rewindHom (P : Under pt.{u}) (n : ℕ) (f : (Δ[n] : SSet) ⟶ H.obj P) :
    (Δ[n] : SSet) ⟶ U.obj P :=
  (ord.homEquiv _ P) (secUnder n ≫ (fat.homEquiv _ P).symm f)

theorem rewindHom_natural {P Q : Under pt.{u}} (n : ℕ) (g : P ⟶ Q) (f : (Δ[n] : SSet) ⟶ H.obj P) :
    rewindHom Q n (f ≫ H.map g) = rewindHom P n f ≫ U.map g := by
  unfold rewindHom
  rw [← ord.homEquiv_naturality_right, Category.assoc, fat.homEquiv_naturality_right_symm]

theorem rewindHom_comp (P : Under pt.{u}) (n : ℕ) (f : (Δ[n] : SSet) ⟶ U.obj P) :
    rewindHom P n (f ≫ cmp.app P) = f := by
  unfold rewindHom
  rw [underlying, ← Category.assoc, secUnder_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- A chosen section of the fat join in a fixed standard horizontal shape
induces a retraction on the entire vertical simplicial row, not just its vertices. -/
def rowRetraction (X : BisimplicialSet.{u}) (a : Vertex X) (n : ℕ) :
    (fatRepresentable X a).obj (op ⦋n⦌) ⟶ (covariantRepresentable X a).obj (op ⦋n⦌) where
  app d := ↾ fun y => (SSet.yonedaEquiv (n := ⦋n⦌) (X := U.obj ((pointedColumns X a).obj d))) (rewindHom ((pointedColumns X a).obj d) n (SSet.yonedaEquiv.symm y))
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro y
    let g := (pointedColumns X a).map θ
    change SSet.yonedaEquiv (rewindHom _ n (SSet.yonedaEquiv.symm ((H.map g).app _ y))) =
      (U.map g).app _ (SSet.yonedaEquiv (rewindHom _ n (SSet.yonedaEquiv.symm y)))
    rw [← SSet.yonedaEquiv_symm_comp, rewindHom_natural, SSet.yonedaEquiv_comp]

theorem rowRetraction_comp (X : BisimplicialSet.{u}) (a : Vertex X) (n : ℕ) :
    (compare X a).app (op ⦋n⦌) ≫ rowRetraction X a n = 𝟙 _ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
  change SSet.yonedaEquiv (rewindHom _ n (SSet.yonedaEquiv.symm ((cmp.app _).app _ y))) = y
  rw [← SSet.yonedaEquiv_symm_comp, rewindHom_comp]
  exact Equiv.apply_symm_apply _ _
/-- The chosen fat-join section is anodyne in the categorical (not asserted
inner-anodyne) sense. -/
theorem categoricalAnodyne_section (n : ℕ) : SSet.categoricalAnodyneExtensions (pointFatJoinStdSection.{u} n) := by
  let : IsSplitMono (pointFatJoinStdSection.{u} n) :=
    IsSplitMono.mk' ⟨_, pointFatJoinStdSection_comp n⟩
  refine ⟨inferInstanceAs (Mono _), ?_⟩
  apply SSet.categoricalEquivalences.of_postcomp (pointFatJoinStdSection n) (pointFatJoinComparison Δ[n])
    (categoricalEquivalences_pointFatJoinComparison_stdSimplex n)
  rw [pointFatJoinStdSection_comp]
  exact SSet.categoricalEquivalences.id_mem _

theorem unpointed_section_rlp {X : BisimplicialSet.{u}} (hX : IsCompleteSegalSpaceSpec X) (n : ℕ) :
    (MorphismProperty.monomorphisms SSet).rlp (horizontalRestriction X (pointFatJoinStdSection n)) := by
  intro A B j hj
  let : Mono j := hj
  exact (horizontalRestriction_hasLiftingProperty_iff_transpose X _ j).2
    (categoricalFibrations_horizontalRestriction_transpose_of_isCompleteSegalSpaceSpec hX j _
      (categoricalAnodyne_section n))
end
end NativeYoneda.Pointed
#print axioms NativeYoneda.Pointed.stdSection_apex
#print axioms NativeYoneda.Pointed.rowRetraction_comp
#print axioms NativeYoneda.Pointed.categoricalAnodyne_section
#print axioms NativeYoneda.Pointed.unpointed_section_rlp
