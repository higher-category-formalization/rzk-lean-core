import NativeYonedaStagedTransport
/-! A coherent choice of inverse family acts by *actual lifts of input
horizontal arrows*, not only by an abstract inverse to an equivalence. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HCF.SourceTriangle HCF.Components HCF.Components.Slice HCF.YonPi
open scoped Simplicial
namespace NativeYoneda.Staged
open Pointed Pointed.Ambient
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Paths
variable {B E T : Pre.{u}} {a : Point B} {e : Hom E B}

def meetI {j : Test} (v w : I.obj j) : I.obj j :=
  ⟨fun k => min (v.val k) (w.val k),fun i k h => min_le_min (v.mono i k h) (w.mono i k h)⟩
theorem meet_zero {j : Test} (i : I.obj j) : meetI i (endpt false j) = endpt false j := by
  apply HCF.SourceTriangle.Ord.ext; funext k; exact min_eq_right (Fin.zero_le _)
theorem zero_meet {j : Test} (i : I.obj j) : meetI (endpt false j) i = endpt false j := by
  apply HCF.SourceTriangle.Ord.ext; funext k; exact min_eq_left (Fin.zero_le _)
theorem meet_one {j : Test} (i : I.obj j) : meetI i (endpt true j) = i := by
  apply HCF.SourceTriangle.Ord.ext; funext k; apply min_eq_left; exact Fin.le_last _
theorem one_meet {j : Test} (i : I.obj j) : meetI (endpt true j) i = i := by
  apply HCF.SourceTriangle.Ord.ext; funext k; apply min_eq_right; exact Fin.le_last _

def initialPart {j : Test} (v : HCF.YonPi.Arrow a j) (i : I.obj j) : HCF.YonPi.Arrow a j where
  run r z := v.run r (meetI (I.pull r i) z)
  reindex q r z := v.reindex q r (meetI (I.pull r i) z)
  start r := by rw [meet_zero]; exact v.start r

theorem initial_pull {j k : Test} (v : HCF.YonPi.Arrow a j) (i : I.obj j) (r : Map k j) :
    (family a).pull r (initialPart v i) = initialPart ((family a).pull r v) (I.pull r i) := rfl

theorem initial_zero {j : Test} (v : HCF.YonPi.Arrow a j) :
    initialPart v (endpt false j) = (mark a).val j := by
  apply HCF.YonPi.Arrow.ext; funext k r z
  change v.run r (meetI (endpt false k) z) = _
  rw [zero_meet]; exact v.start r

theorem initial_one {j : Test} (v : HCF.YonPi.Arrow a j) :
    initialPart v (endpt true j) = v := by
  apply HCF.YonPi.Arrow.ext; funext k r z
  change v.run r (meetI (endpt true k) z) = _
  rw [one_meet]

theorem initial_target {j : Test} (v : HCF.YonPi.Arrow a j) (i : I.obj j) :
    (target a).val (initialPart v i) = v.run (ident j) i := by
  change v.run (ident j) (meetI i (endpt true j)) = _
  rw [meet_one]

/-- The whole interval over the original arrow, for any generalized family,
parameter and ordered arrow at their common stage. -/
def transported {j : Test} (F : Nested (T:=T) (target a) e) (t : T.obj j)
    (v : HCF.YonPi.Arrow a j) (i : I.obj j) : E.obj j :=
  (unpack F).val t (initialPart v i)

theorem transported_over {j} (F : Nested (T:=T) (target a) e) (t : T.obj j)
    (v : HCF.YonPi.Arrow a j) (i : I.obj j) :
    e.val (transported F t v i) = v.run (ident j) i :=
  ((unpack F).over t _).trans (initial_target _ _)

theorem transported_zero {j} (F : Nested (T:=T) (target a) e) (t : T.obj j)
    (v : HCF.YonPi.Arrow a j) :
    transported F t v (endpt false j) = evid a F t := by
  rw [transported, initial_zero]; rfl

theorem transported_one {j} (F : Nested (T:=T) (target a) e) (t : T.obj j)
    (v : HCF.YonPi.Arrow a j) :
    transported F t v (endpt true j) = (unpack F).val t v := by
  rw [transported, initial_one]

theorem transported_restrict {j k} (F : Nested (T:=T) (target a) e) (t : T.obj j)
    (v : HCF.YonPi.Arrow a j) (i : I.obj j) (r : Map k j) :
    E.pull r (transported F t v i) =
    transported F (T.pull r t) ((family a).pull r v) (I.pull r i) :=
  (unpack F).natural r t _
end Paths

variable {X E : BisimplicialSet.{u}} (a : Vertex X) (p : E ⟶ X)
abbrev D := verticalSliceMappingSpace p (fatProjection X a)
abbrev V := QFN.Fiber p a

def rowPoint {K : SSet.{u}} (y : K ⟶ V a p) : verticalParameter K ⟶ E :=
  (verticalParameterHomEquiv K E).symm (y ≫ pullback.fst _ _)

theorem source_general {K : SSet.{u}} (F : direct a p K) :
    nativeMap (sourceEvid a p F) = rowPoint a p (result a p F) := by
  apply (verticalParameterHomEquiv K E).injective
  rw [rowPoint,Equiv.apply_symm_apply]
  change (nativeMap (sourceEvid a p F)).app (op ⦋0⦌) = result a p F ≫ pullback.fst _ _
  rw [source_leg,evaluated]

theorem transported_input {K : SSet.{u}} (F : direct a p K) (y : K ⟶ V a p) (hy : result a p F = y)
    (j : Test) (t : Obj (verticalParameter K) j) (v : (StageArr a).obj j) :
    Paths.transported F t v (endpt false j) = (map (rowPoint a p y)).val t := by
  rw [Paths.transported_zero,← hy,← source_general]; rfl

/-- The inverse represented by this original staged family has a strict
right triangle, an explicit coherent left triangle over the very same
evaluation, and its action is by the concrete horizontal lifts above. -/
theorem transport_inverse (hX : IsCompleteSegalSpaceSpec X) (hp : IsReedyLeftFibration p) :
    ∃ (P : direct a p (V a p)) (s : V a p ⟶ D a p) (H : D a p ⊗ SSet.coherentIso.{u} ⟶ D a p),
      toMapping a p _ P = s ∧ result a p P = 𝟙 _ ∧ s ≫ universal a p = 𝟙 _ ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = universal a p ≫ s ∧
      lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = 𝟙 _ ∧ H ≫ universal a p = fst _ _ ≫ universal a p ∧
      ∀ (j : Test) (t : Obj (verticalParameter (V a p)) j) (v : (StageArr a).obj j),
        (∀ i : I.obj j, (map p).val (Paths.transported P t v i) = v.run (ident j) i) ∧
        Paths.transported P t v (endpt false j) = (map (rowPoint a p (𝟙 _))).val t ∧
        Paths.transported P t v (endpt true j) = (unpack P).val t v := by
  obtain ⟨s,H,h₁,h₂,h₃,h₄⟩ := fatEvaluation_coherent hX p hp a
  let P := (toMapping a p _).symm s
  have hs : toMapping a p _ P = s := Equiv.apply_symm_apply _ _
  have hP : result a p P = 𝟙 _ := by rw [evaluated,hs]; exact h₁
  refine ⟨P,s,H,hs,hP,?_,?_,h₃,?_,fun j t v => ⟨fun i => Paths.transported_over P t v i,
    transported_input a p P (𝟙 _) hP j t v,Paths.transported_one P t v⟩⟩
  · rw [exact_map]; exact h₁
  · rw [exact_map]; exact h₂
  · rw [exact_map]; exact h₄
end
end NativeYoneda.Staged
#print axioms NativeYoneda.Staged.Paths.initial_target
#print axioms NativeYoneda.Staged.Paths.transported_restrict
#print axioms NativeYoneda.Staged.transport_inverse
