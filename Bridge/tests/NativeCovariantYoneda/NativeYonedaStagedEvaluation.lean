import NativeYonedaStageArrows
import NativeYonedaStagedPi
/-! The *same* two-stage Π witness and its ordered interval family, without
substituting the native family for that staged input. The output compares
actual simplicial maps on every K, not just a value on global points. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.Components HCF.Components.Slice HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E T : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)
abbrev projection := HCF.YonPi.target (vert X a)
abbrev direct (K : SSet.{u}) := Nested (T:=pre (verticalParameter K)) (projection a) (map p)

theorem image_target {j : Test} (w : Obj (obj X a) j) :
    (projection a).val ((nativeToStaged a).val w) = (map (fatProjection X a)).val w :=
  congrArg (fun m => m.val (J:=j) w) (targets a)

theorem from_target {j : Test} (z : (StageArr a).obj j) :
    (map (fatProjection X a)).val ((stagedToNative a).val z) = (projection a).val z := by
  rw [← image_target]
  exact congrArg (fun m => (projection a).val (m.val (J:=j) z)) (staged_round a)

def transfer (s : Sect (T:=pre T) (projection a) (map p)) :
    Sect (T:=pre T) (map (fatProjection X a)) (map p) where
  val t w := s.val t ((nativeToStaged a).val w)
  over t w := (s.over t _).trans (image_target a w)
  natural r t w := (s.natural r t _).trans (congrArg (s.val _) ((nativeToStaged a).natural r w))

def transferBack (s : Sect (T:=pre T) (map (fatProjection X a)) (map p)) :
    Sect (T:=pre T) (projection a) (map p) where
  val t w := s.val t ((stagedToNative a).val w)
  over t w := (s.over t _).trans (from_target a w)
  natural r t w := (s.natural r t _).trans (congrArg (s.val _) ((stagedToNative a).natural r w))

def sectionIso :
    Sect (T:=pre T) (projection a) (map p) ≃ Sect (T:=pre T) (map (fatProjection X a)) (map p) where
  toFun := transfer a p
  invFun := transferBack a p
  left_inv s := by
    apply Sect.ext; funext j t w
    exact congrArg (fun m => s.val t (m.val (J:=j) w)) (staged_round a)
  right_inv s := by
    apply Sect.ext; funext j t w
    exact congrArg (fun m => s.val t (m.val (J:=j) w)) (native_round a)

def directSections (K : SSet.{u}) :
    direct a p K ≃ Sections (fatProjection X a) p (verticalParameter K) :=
  (⟨unpack,pack,pack_unpack,unpack_pack⟩ :
      direct a p K ≃ Sect (T:=pre (verticalParameter K)) (projection a) (map p)).trans
    ((sectionIso a p).trans ⟨fromSect _ _ _,toSect _ _ _,fun _ => rfl,fun _ => rfl⟩)

def toMapping (K : SSet.{u}) : direct a p K ≃ (K ⟶ verticalSliceMappingSpace p (fatProjection X a)) :=
  (directSections a p K).trans (verticalSliceMappingSpaceHomEquiv p _ K).symm

theorem at_argument {K : SSet.{u}} (F : direct a p K) {j k l : Test} (t : Obj (verticalParameter K) j)
    (r : Map k j) (z : Obj X k) (s : Map l k) (arg : HCF.YonPi.Ordered (vert X a) l (pull X s z)) :
    HCF.YonPi.apply2 (vert X a) (map p) F t r z s arg =
      (map (directSections a p K F).val).val (J:=l)
        ((stagedToNative a).val (HCF.YonPi.extend _ arg),pull (verticalParameter K) (s ≫ᵀ r) t) := by
  rw [slice_on_original]
  exact congrArg (fun h => (unpack F).val _ (h.val (J:=l) (HCF.YonPi.extend _ arg))) (staged_round a).symm

def sourceEvid {K : SSet.{u}} (F : direct a p K) : Hom (pre (verticalParameter K)) (pre E) :=
  ⟨fun t => HCF.YonPi.evid (vert X a) F t,fun r t => HCF.YonPi.eval_generalized _ _ t r⟩

theorem source_at_mark {K : SSet.{u}} (F : direct a p K) :
    fatIn X a K ≫ (directSections a p K F).val = nativeMap (sourceEvid a p F) := by
  apply NatTrans.ext; funext n; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro t
  let j := test n d
  let s := (vertexObjectIsTerminal.from (verticalParameter K))
  change (unpack F).val (J:=j) t ((nativeToStaged a).val ((map (fatMarkMap X a)).val (J:=j) ((map s).val t))) =
    HCF.YonPi.evid (vert X a) F t
  rw [unit_unique ((map s).val (J:=j) t)]
  change (unpack F).val (J:=j) t ((nativeToStaged a).val ((point (fatMarkMap X a)).val j)) = _
  rw [identity_match]; rfl

theorem source_leg {K : SSet.{u}} (F : direct a p K) :
    (nativeMap (sourceEvid a p F)).app (op ⦋0⦌) =
      (toMapping a p K F ≫ fatEvaluation p a) ≫ pullback.fst _ _ := by
  rw [← source_at_mark,← fatRead]
  rw [show verticalSliceMappingSpaceHomEquiv p (fatProjection X a) K (toMapping a p K F) =
      directSections a p K F from Equiv.apply_symm_apply _ _]

/-- The data leg is the staged source expression, defined by its two
applications. Only the proof of the side condition uses the native comparison. -/
def result {K : SSet.{u}} (F : direct a p K) : K ⟶ QFN.Fiber p a :=
  pullback.lift ((nativeMap (sourceEvid a p F)).app (op ⦋0⦌)) (SSet.stdSimplex.isTerminalObj₀.from K) (by
    rw [source_leg,Category.assoc,pullback.condition,← Category.assoc]
    congr 1
    apply SSet.stdSimplex.isTerminalObj₀.hom_ext)

theorem evaluated {K : SSet.{u}} (F : direct a p K) :
    result a p F = toMapping a p K F ≫ fatEvaluation p a := by
  apply pullback.hom_ext
  · rw [result,pullback.lift_fst,source_leg]
  · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
end
end NativeYoneda.Staged
#print axioms NativeYoneda.Staged.toMapping
#print axioms NativeYoneda.Staged.at_argument
#print axioms NativeYoneda.Staged.source_at_mark
#print axioms NativeYoneda.Staged.evaluated
