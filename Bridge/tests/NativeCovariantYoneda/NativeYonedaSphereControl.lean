import NativeYonedaFatEvaluation
import NativeYonedaSphereCocycles
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction
import LeanFormalizations.CompleteSegalSpaces.CoherentNervePoset
import LeanFormalizations.CompleteSegalSpaces.ModelCotensorComparison
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
/-! Native higher-homotopy control for the fixed-source-arrow evaluation over the walking arrow. The alternating-cocycle construction and elementary coefficient calculations come from the historical frozen fixture; evaluation below does not come from it. No C1 dependency. -/
namespace NativeYoneda.Sphere
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
namespace QGA
noncomputable section
universe u
/-- Over any terminal base, absolute and relative weighted restrictions
are the same lifting test up to an *actual codomain isomorphism*. -/
theorem rel_abs {E T : BisimplicialSet.{u}} (hT : IsTerminal T) (p : E ⟶ T) {K L : SSet.{u}} (i : K ⟶ L) :
    (monomorphisms SSet.{u}).rlp (horizontalRestriction E i) →
      (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p i) := by
  let q := pullback.fst (horizontalWeightedLimitMap p K) (horizontalRestriction T i)
  let : IsIso (horizontalRestriction T i) :=
    isIso_of_isTerminal (hT.isTerminalObj (horizontalWeightedLimitFunctor L) T)
      (hT.isTerminalObj (horizontalWeightedLimitFunctor K) T) _
  let : IsIso q := inferInstanceAs (IsIso (pullback.fst _ _))
  let e : Arrow.mk (relativeHorizontalRestriction p i) ≅ Arrow.mk (horizontalRestriction E i) :=
    Arrow.isoMk (Iso.refl _) (asIso q) (by change 𝟙 _ ≫ horizontalRestriction E i = relativeHorizontalRestriction p i ≫ q; rw [Category.id_comp]; exact (relativeHorizontalRestriction_fst p i).symm)
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e).2
/-- The coherent nerve of every Kan simplicial set is a genuine Reedy-left
coefficient over any terminal bisimplicial base. The argument uses the
initial vertex, not only ordinary Reedy fibrancy or the Segal conditions. -/
theorem coherent_left (A : SSet.{u}) [A.KanComplex] {T : BisimplicialSet.{u}} (hT : IsTerminal T) (p : coherentNerve.obj A ⟶ T) :
    IsReedyLeftFibration p := by
  refine ⟨(isReedyFibration_iff_isReedyFibrant_of_isTerminal hT p).2 (coherentNerve_isReedyFibrant_of_quasicategory A),?_⟩
  intro n
  let i := horizontalInitialVertex.{u} n
  apply rel_abs hT p i
  let e : Arrow.mk (horizontalRestriction (coherentNerve.obj A) i) ≅
      Arrow.mk (ordinalGroupoidSingular.map ((pre i).app A)) :=
    Arrow.isoMk (coherentNerveWeightedLimitIso Δ[n] A) (coherentNerveWeightedLimitIso Δ[0] A)
      (coherentNerveWeightedLimitIso_natural_weight i A).symm
  apply ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e).2
  apply ordinalGroupoidSingular_rlp_monomorphisms
  exact SSet.anodyneExtensions.rlp_pre (Q := A) (i := i) (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_initialVertex n))
end
end QGA
open CategoryTheory CategoryTheory.MonoidalClosed CategoryTheory.MonoidalCategory Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace Helpers
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
theorem baseChange {P E Z X : BisimplicialSet.{u}}
    {a : P ⟶ E} {p : P ⟶ Z} {f : E ⟶ X} {g : Z ⟶ X}
    (h : IsPullback a p f g) (hf : IsReedyLeftFibration f) : IsReedyLeftFibration p :=
  ⟨isReedyFibration_of_isPullback h hf.1,fun n => (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_relativeHorizontalRestriction_of_isPullback h (horizontalInitialVertex n)) (hf.2 n)⟩


def pointWeight (A : SSet.{0}) : (ihom (Δ[0] : SSet.{0})).obj A ≅ A := by
  let e : (Δ[0] : SSet.{0}) ≅ (𝟙_ SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  exact ((internalHom.mapIso e.symm.op).app A) ≪≫ MonoidalClosed.unitIsoSelf A

abbrev C (B : SSet.{u}) := (Functor.const SimplexCategoryᵒᵖ).obj B
abbrev projection (X : BisimplicialSet.{u}) (B : SSet.{u}) :=
  CartesianMonoidalCategory.fst X (C B)
abbrev label (X : BisimplicialSet.{u}) (B : SSet.{u}) :=
  CartesianMonoidalCategory.snd X (C B)

abbrev fiber (X : BisimplicialSet.{u}) (a : Vertex X) (B : SSet.{u}) :=
  pullback ((projection X B).app (op ⦋0⦌)) (SSet.const (X := (Δ[0] : SSet.{u})) a)
def fiberEquiv (X : BisimplicialSet.{u}) (a : Vertex X) (T B : SSet.{u}) :
    (T ⟶ fiber X a B) ≃ (T ⟶ B) where
  toFun y := y ≫ pullback.fst _ _ ≫ (label X B).app (op ⦋0⦌)
  invFun l := pullback.lift (CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from T ≫ SSet.const a) l)
      (SSet.stdSimplex.isTerminalObj₀.from T) (CartesianMonoidalCategory.lift_fst _ _)
  left_inv y := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]
        change _ = (y ≫ pullback.fst _ _) ≫ (projection X B).app (op ⦋0⦌)
        rw [Category.assoc,pullback.condition,← Category.assoc]
        congr 1
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [CartesianMonoidalCategory.lift_snd,Category.assoc]
        rfl
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv l := by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc]
    exact CartesianMonoidalCategory.lift_snd _ _


end
end Helpers
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory Limits Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHM
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev K := QHI.code
/-- Restriction from the codiscrete ordinal to its ordered spine of vertices. -/
def restrictK : ordinalGroupoidSingular.obj K ⟶ K where
  app d := ↾ fun f => SSet.yonedaEquiv ((simplexToOrdinalGroupoid.app d.unop) ≫ f)
  naturality {d e} α := by
    apply ConcreteCategory.hom_ext; intro f
    let g : ordinalGroupoidNerve.obj d.unop ⟶ K := f
    change SSet.yonedaEquiv (simplexToOrdinalGroupoid.app e.unop ≫ ordinalGroupoidNerve.map α.unop ≫ g) =
      K.map α.unop.op (SSet.yonedaEquiv (simplexToOrdinalGroupoid.app d.unop ≫ g))
    rw [SSet.yonedaEquiv_naturality,← Category.assoc,← simplexToOrdinalGroupoid.naturality α.unop,Category.assoc]
/-- An *unordered* tuple of vertices of the codiscrete ordinal can be used to
pull back an alternating cocycle. No extension property for arbitrary Kan
complexes is assumed. -/
def extendCocycle {n : SimplexCategory} (c : K.obj (op n)) : ordinalGroupoidNerve.obj n ⟶ K where
  app d := ↾ fun t => QHI.reindex (fun i => (t.obj i).as.down) c
  naturality {_ _} _ := by apply ConcreteCategory.hom_ext; intro t; rfl
def unfoldK : K ⟶ ordinalGroupoidSingular.obj K where
  app d := ↾ fun c => extendCocycle c
  naturality {_ _} _ := by apply ConcreteCategory.hom_ext; intro c; rfl
theorem split : unfoldK ≫ restrictK = 𝟙 K := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro c; rfl
abbrev X := QFT.X 1
abbrev a := QFT.root 1
abbrev L := coherentNerve.obj K
abbrev p : X ⊗ L ⟶ X := fst X L
abbrev F := QFN.Fiber p a
theorem left : IsReedyLeftFibration p := by
  have : K.KanComplex := QHK.kan
  let q : L ⟶ QFT.X 0 := vertexObjectIsTerminal.from L
  have hq := QGA.coherent_left K vertexObjectIsTerminal q
  let h := IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct X L) vertexObjectIsTerminal
  exact Helpers.baseChange h.flip hq
def proj : F ⟶ L.obj (op ⦋0⦌) := pullback.fst _ _ ≫ (snd X L).app _
def row : F ≅ ordinalGroupoidSingular.obj K := by
  have : IsIso proj := by
    apply isIso_of_yoneda_map_bijective; intro T
    exact (Helpers.fiberEquiv X a T (L.obj (op ⦋0⦌))).bijective
  exact asIso proj ≪≫ (horizontalWeightedLimitStdSimplex L 0).symm ≪≫
    coherentNerveWeightedLimitIso (Δ[0] : SSet.{0}) K ≪≫
    ordinalGroupoidSingular.mapIso (Helpers.pointWeight K)
def i : K ⟶ F := unfoldK ≫ row.inv
def r : F ⟶ K := row.hom ≫ restrictK
theorem retr : i ≫ r = 𝟙 K := by simp [i,r,split]
theorem fiberKan : F.KanComplex := kanComplex_covariantYonedaFiber left.1 a
end
end QHM
open CategoryTheory
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHO
noncomputable section
abbrev P (n : ℕ) := ULift.{0} (Fin (n+1))
def ordinalIso (n : ℕ) :
    QFT.X n ≅ coherentNerve.obj (nerve (P n)) := by
  let A := nerve (P n)
  let X := coherentNerve.obj A
  let e := verticallyDiscreteAdjRowZero.counit.app X
  let : IsIso e := isIso_verticallyDiscreteCounit_poset_nerve (P n)
  exact verticallyDiscrete.mapIso (SSet.stdSimplex.isoNerve n) ≪≫
    verticallyDiscrete.mapIso ((coherentNerveCompRowZeroIso.app A).symm) ≪≫ asIso e
theorem ordinal_css (n : ℕ) : IsCompleteSegalSpaceSpec (QFT.X n) :=
  ObjectProperty.prop_of_iso IsCompleteSegalSpaceSpec (ordinalIso n).symm
    (coherentNerve_completeSegal_conditions_of_quasicategory _)
theorem walking_css : IsCompleteSegalSpaceSpec QHM.X := ordinal_css 1

end
end QHO
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace QHN
noncomputable section
set_option backward.isDefEq.respectTransparency false
def bd {X : SSet.{0}} (x : X _⦋0⦌) : (∂Δ[2] : SSet.{0}) ⟶ (SSet.Subcomplex.ofSimplex x : SSet.{0}) :=
  SSet.const ⟨x,SSet.Subcomplex.mem_ofSimplex_obj _⟩
abbrev R {X : SSet.{0}} (x : X _⦋0⦌) := SSet.RelativeMorphism (SSet.boundary 2) (SSet.Subcomplex.ofSimplex x) (bd x)
abbrev C {X : SSet.{0}} (x : X _⦋0⦌) := SSet.RelativeMorphism.HomotopyClass (SSet.boundary 2) (SSet.Subcomplex.ofSimplex x) (bd x)
variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} (u : X ⟶ Y) (h : u.app _ x = y)
def post (f : R x) : R y := f.comp (SSet.RelativeMorphism.ofSimplex₀ u x y h) (by simp [bd])
def postClass : C x → C y :=
  Quot.lift (fun f => (post u h f).homotopyClass) (fun _ _ ⟨H⟩ =>
    (H.postcomp (SSet.RelativeMorphism.ofSimplex₀ u x y h) (by simp [bd])).eq)
abbrev base : QHM.F _⦋0⦌ := QHM.i.app _ QHL.pt
theorem based : QHM.r.app _ base = QHL.pt :=
  ConcreteCategory.congr_hom (NatTrans.congr_app QHM.retr _) _
def lift (f : QHL.R) : R base := post QHM.i rfl f
theorem drop_lift (f : QHL.R) : post QHM.r based (lift f) = f := by
  apply SSet.RelativeMorphism.ext
  change (f.map ≫ QHM.i) ≫ QHM.r = f.map
  rw [Category.assoc,QHM.retr,Category.comp_id]
theorem distinct : (lift QHL.gen).homotopyClass ≠ (lift QHL.trivial).homotopyClass := by
  intro e
  have z := congrArg (postClass QHM.r based) e
  change (post QHM.r based (lift QHL.gen)).homotopyClass = (post QHM.r based (lift QHL.trivial)).homotopyClass at z
  rw [drop_lift,drop_lift] at z
  exact QHL.distinct z
abbrev A := verticalSliceMappingSpace QHM.p (Pointed.fatProjection QHM.X QHM.a)
abbrev ev : A ⟶ QHM.F := Pointed.fatEvaluation QHM.p QHM.a
/-- A strict right inverse lets us test distinguishability entirely on the specified map, without reducing the large concrete total space. -/
theorem detect_of_split {A B : SSet.{0}} (e : A ⟶ B) (s : B ⟶ A) (he : s ≫ e = 𝟙 B)
    {b : B _⦋0⦌} (f g : R b) (hd : f.homotopyClass ≠ g.homotopyClass) :
    ∃ (w : A _⦋0⦌) (hw : e.app _ w = b) (α β : R w), α.homotopyClass ≠ β.homotopyClass ∧
      (post e hw α).homotopyClass ≠ (post e hw β).homotopyClass := by
  let w := s.app _ b
  have hw : e.app _ w = b := ConcreteCategory.congr_hom (NatTrans.congr_app he _) b
  let α := post s (y := w) rfl f
  let β := post s (y := w) rfl g
  have retract (z : R b) : post e hw (post s (y := w) rfl z) = z := by
    apply SSet.RelativeMorphism.ext
    change (z.map ≫ s) ≫ e = z.map
    rw [Category.assoc,he,Category.comp_id]
  have h : (post e hw α).homotopyClass ≠ (post e hw β).homotopyClass := by
    dsimp only [α,β]; rw [retract,retract]; exact hd
  exact ⟨w,hw,α,β,fun h' => h (congrArg (postClass e hw) h'),h⟩
/-- Evaluation at the constant horizontal identity distinguishes the two based spheres on the true fixed-source section space. -/
theorem detected : ∃ (w : A _⦋0⦌) (hw : ev.app _ w = base)
    (α β : R w), α.homotopyClass ≠ β.homotopyClass ∧
      (post ev hw α).homotopyClass ≠ (post ev hw β).homotopyClass := by
  obtain ⟨s,_H,hs,_,_,_⟩ := Pointed.fatEvaluation_coherent QHO.walking_css QHM.p QHM.left QHM.a
  exact detect_of_split ev s hs (lift QHL.gen) (lift QHL.trivial) distinct
end
end QHN
open CategoryTheory Opposite
open scoped Simplicial
namespace QHQ
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- On a *based triangle with its entire boundary fixed*, equality on every
vertex and edge holds automatically; it cannot certify the relative homotopy
class of the triangle. More generally the two maps agree on all simplices
whose image misses at least one of the three vertices. -/
theorem agree_on_boundary {Y : SSet.{0}} {w : Y _⦋0⦌} (f g : QHN.R w)
    {n : SimplexCategoryᵒᵖ} (z : (Δ[2] : SSet.{0}).obj n)
    (h : z ∈ (SSet.boundary 2).obj n) :
    f.map.app n z = g.map.app n z := by
  let zz : (∂Δ[2] : SSet.{0}).obj n := ⟨z,h⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app f.comm n) zz).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app g.comm n) zz).symm
theorem low {d : ℕ} (hd : d ≤ 1) (z : (Δ[2] : SSet.{0}) _⦋d⦌) :
    z ∈ (SSet.boundary 2).obj _ := by
  apply (SSet.mem_boundary_iff_notMem_range z).2
  by_contra! h
  have hs : Function.Surjective z := by intro i; exact h i
  have hi := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at hi
  omega
/-- Explicit CSS/Reedy-left/Kan fixture: the same evaluation agrees on all
vertex/edge probes of both chosen input families yet sends them to distinct
*relative* 2-classes. There is no claim about absolute homotopy of the maps. -/
theorem insufficient : ∃ (w : QHN.A _⦋0⦌) (hw : (QHN.ev).app _ w = QHN.base)
    (α β : QHN.R w),
    (∀ (d : ℕ) (_hd : d ≤ 1) (z : (Δ[2] : SSet.{0}) _⦋d⦌), α.map.app _ z = β.map.app _ z) ∧
    α.homotopyClass ≠ β.homotopyClass ∧
    (QHN.post (QHN.ev) hw α).homotopyClass ≠ (QHN.post (QHN.ev) hw β).homotopyClass := by
  obtain ⟨w,hw,α,β,h,h'⟩ := QHN.detected
  exact ⟨w,hw,α,β,fun _ hd z => agree_on_boundary α β z (low hd z),h,h'⟩
end
end QHQ
end NativeYoneda.Sphere
#print axioms NativeYoneda.Sphere.QHO.walking_css
#print axioms NativeYoneda.Sphere.QHM.left
#print axioms NativeYoneda.Sphere.QHM.fiberKan
#print axioms NativeYoneda.Sphere.QHN.detected
#print axioms NativeYoneda.Sphere.QHQ.insufficient
