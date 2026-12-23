import NativeYonedaPointed
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence

/-! Match the fat/ordinary mate with the existing standard column comparison.
Categorical equivalence here is asserted only for a column which is a
quasicategory, not automatically for the entire bisimplicial map. -/
open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial
namespace NativeYoneda.Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem fixedSource_cast {C T : SSet.{u}} {x y : C _⦋0⦌} (h : x = y) (f : T ⟶ fixedSourceArrows x) :
    (fixedSourceArrowsHomEquiv y (f ≫ eqToHom (congrArg fixedSourceArrows h))).val =
      (fixedSourceArrowsHomEquiv x f).val := by subst y; simp

abbrev pointTransport {C : SSet.{u}} (x : C _⦋0⦌) : H.obj (atPoint x) ⟶ fixedSourceArrows x :=
  eqToHom (congrArg fixedSourceArrows (SSet.yonedaEquiv_const x))

theorem compare_standard {C : SSet.{u}} (x : C _⦋0⦌) :
    cmp.app (atPoint x) ≫ pointTransport x = pointUndercategoryToFixedSourceArrows x := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro v
  let k := SSet.yonedaEquiv.symm v
  have h : (k ≫ cmp.app (atPoint x)) ≫ pointTransport x = k ≫ pointUndercategoryToFixedSourceArrows x := by
    apply (fixedSourceArrowsHomEquiv x).injective
    apply Subtype.ext
    rw [pointTransport, fixedSource_cast (SSet.yonedaEquiv_const x)]
    exact ((cylinder (P:=atPoint x) k).trans (by
      rw [cylinderToPrefixJoin_stdSimplex])).trans
        (pointUndercategoryToFixedSourceArrows_computation x k).symm
  simpa only [Category.assoc, SSet.yonedaEquiv_comp, k, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv h

theorem compare_categorical {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    SSet.categoricalEquivalences (cmp.app (atPoint x)) := by
  apply (SSet.categoricalEquivalences.cancel_right_of_respectsIso _ (pointTransport x)).1
  rw [compare_standard]
  exact categoricalEquivalences_pointUndercategoryToFixedSourceArrows x

/-- The mate is a monomorphism even when the ambient pointed column need not
be a quasicategory. This uses the split epi collapse of each standard prism. -/
theorem mono_cmp (P : Under pt.{u}) : Mono (cmp.app P) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).2
  intro u v heq
  let f := SSet.yonedaEquiv.symm u
  let g := SSet.yonedaEquiv.symm v
  have eq : f ≫ cmp.app P = g ≫ cmp.app P := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp,f,g,Equiv.apply_symm_apply] using heq
  have cyl := congrArg (fun w => (fixedSourceArrowsHomEquiv _ w).val) eq
  rw [cylinder,cylinder,cylinderToPrefixJoin_stdSimplex] at cyl
  let : IsSplitEpi (cylinderToPrefixPointJoin.{u} n) := isSplitEpi_cylinderToPrefixPointJoin n
  have underEq : (ord.homEquiv _ P).symm f = (ord.homEquiv _ P).symm g :=
    Under.UnderMorphism.ext ((cancel_epi _).1 cyl)
  exact SSet.yonedaEquiv.symm.injective ((ord.homEquiv _ P).symm.injective underEq)

/-- Arbitrary vertical degree, not just the horizontal column of vertical
vertices. The section of a trivial horizontal horn-restriction supplies a
filler at the actual vertical parameter. -/
theorem quasicategory_column {X : BisimplicialSet.{u}} (hX : IsSegalSpace X) (d : SimplexCategoryᵒᵖ) :
    (horizontalColumn X d).Quasicategory where
  hornFilling' n i horn h₀ hₙ := by
    let p := horizontalRestriction X Λ[n+2, i].ι
    have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
      rw [SSet.rlp_monomorphisms]; exact hX.2 n i h₀ hₙ
    obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hp
    refine ⟨s.app d horn, ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs d) horn).symm

/-- In a Segal base every *horizontal column* of the pointed map is a
categorical equivalence. This does not assert a vertical Reedy equivalence. -/
theorem compare_columns {X : BisimplicialSet.{u}} (hX : IsSegalSpace X) (a : Vertex X)
    (d : SimplexCategoryᵒᵖ) :
    SSet.categoricalEquivalences (cmp.app ((pointedColumns X a).obj d)) := by
  let : (horizontalColumn X d).Quasicategory := quasicategory_column hX d
  exact compare_categorical (vertexInColumn X a d)

/-- Monicity really holds for the bisimplicial map, independently of fibrancy. -/
theorem mono_compare (X : BisimplicialSet.{u}) (a : Vertex X) : Mono (compare X a) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro n
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  exact (NatTrans.mono_iff_mono_app _).1 (mono_cmp ((pointedColumns X a).obj d)) n

end
end NativeYoneda.Pointed
#print axioms NativeYoneda.Pointed.compare_standard
#print axioms NativeYoneda.Pointed.compare_categorical
#print axioms NativeYoneda.Pointed.mono_cmp
#print axioms NativeYoneda.Pointed.quasicategory_column
#print axioms NativeYoneda.Pointed.compare_columns
#print axioms NativeYoneda.Pointed.mono_compare
