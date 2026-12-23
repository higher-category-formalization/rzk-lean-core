import NativeYonedaStages
/-! The original two-stage dependent application with its middle and inner
restriction laws, instantiated on the actual geometric fixed-source object
and coefficient, agrees with the native mapping family on *all* tests.
The comparison with the independently represented staged interval is separate. -/
open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged
open Pointed
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X B E Z : BisimplicialSet.{u}} (q : Z ⟶ B) (p : E ⟶ B)
abbrev Sections (T : BisimplicialSet.{u}) := {s : Z ⊗ T ⟶ E // s ≫ p = fst Z T ≫ q}
def toSect (T : BisimplicialSet.{u}) (s : Sections q p T) :
    Sect (T:=pre T) (map q) (map p) where
  val t w := (map s.val).val (w,t)
  over := by
    intro j t w
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app s.property (op ⦋j.h⦌)) (op ⦋j.v⦌)) (show Obj (Z ⊗ T) j from (w,t))
  natural r t w := (map s.val).natural r (w,t)
def sectionMorph (T : BisimplicialSet.{u}) (s : Sect (T:=pre T) (map q) (map p)) :
    Hom (pre (Z ⊗ T)) (pre E) where
  val x := s.val x.2 x.1
  natural r x := s.natural r x.2 x.1
def fromSect (T : BisimplicialSet.{u}) (s : Sect (T:=pre T) (map q) (map p)) : Sections q p T :=
  ⟨nativeMap (sectionMorph q p T s),by
    apply NatTrans.ext; funext n; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; intro x
    exact s.over (J:=test n d) x.2 x.1⟩
def stagedSections (T : BisimplicialSet.{u}) :
    Nested (T:=pre T) (map q) (map p) ≃ Sections q p T where
  toFun s := fromSect q p T (unpack s)
  invFun s := pack (toSect q p T s)
  left_inv s := by change pack (unpack s) = s; exact pack_unpack s
  right_inv s := by
    change fromSect q p T (unpack (pack (toSect q p T s))) = s
    rw [unpack_pack]; rfl

variable (a : Vertex B)
def stagedMapping (K : SSet.{u}) :
    Nested (T:=pre (verticalParameter K)) (map (fatProjection B a)) (map p) ≃
    (K ⟶ verticalSliceMappingSpace p (fatProjection B a)) :=
  (stagedSections (fatProjection B a) p _).trans (verticalSliceMappingSpaceHomEquiv p _ K).symm

/-- The strictly computed midpoint via the two curried arguments, evaluated
on the native identity at any horizontal/vertical test and parameter. -/
def marked (j : Test) : Obj (fatRepresentable B a) j :=
  (map (fatMarkMap B a)).val
    (J:=j) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))

theorem apply_at_stage {K : SSet.{u}} (F : Nested (T:=pre (verticalParameter K)) (map (fatProjection B a)) (map p))
    {i j l} (t : Obj (verticalParameter K) j) (r : Map i j) (z : Obj B i) (s : Map l i)
    (w : Obj (fatRepresentable B a) l) (hw : (map (fatProjection B a)).val w = pull B s z) :
    F.app t r z s w hw =
      (map ((verticalSliceMappingSpaceHomEquiv p _ K (stagedMapping p a K F)).val)).val
        (J:=l) (w,pull (verticalParameter K) (s ≫ᵀ r) t) := by
  rw [show (verticalSliceMappingSpaceHomEquiv p _ K (stagedMapping p a K F)) =
      (stagedSections (fatProjection B a) p _ F) from Equiv.apply_symm_apply _ _]
  exact (at_fresh F t r z s w hw).symm
end
end NativeYoneda.Staged
#print axioms NativeYoneda.Staged.stagedMapping
#print axioms NativeYoneda.Staged.apply_at_stage
