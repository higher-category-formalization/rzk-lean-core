import RzkBridge.OrdinalSelected
import RzkBridge.OrdinalLower
import RzkBridge.OrdinalCodes
import RzkBridge.ReedyClassifiers

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge

noncomputable section

private theorem small : (1 : Cardinal.{0}) < 2 :=
  by exact_mod_cast (show (1 : Nat) < 2 by decide)

private theorem le : (2 : Cardinal.{0}) ≤ 3 :=
  by exact_mod_cast (show (2 : Nat) ≤ 3 by decide)

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ (Functor.const Degree : SSet.{0} ⥤ BisimplicialSet.{0})

private def endpoint (b : Bool) : pointContext.{0} ⟶ discrete.obj Bool :=
  discrete.map (↾fun _ => b)

private instance : Mono (endpoint false) :=
  ⟨fun _ _ _ => pointContextIsTerminal.hom_ext _ _⟩

-- The extension has to choose coordinates at a genuinely new point.
example : ¬ ∃ f : pointContext.{0} ⟶ pointContext.{0}, f ≫ endpoint false = endpoint true := by
  rintro ⟨f, h⟩
  exact Bool.noConfusion (show false = true from congrArg
    (fun a : pointContext.{0} ⟶ discrete.obj Bool =>
      (a.app zeroDegree).app zeroDegree PUnit.unit) h)

private abbrev old := identityDisplay pointContext.{0} small
private abbrev enlarged := identityDisplay (discrete.obj Bool) small
private abbrev charts := old.ordinalCharts le
private theorem square :
    IsPullback (endpoint false) old.proj enlarged.proj (endpoint false) :=
  IsPullback.of_id_snd

example : endpoint false ≫ (RealizedTable.ofCharts enlarged (charts.extend le square)).code =
    (RealizedTable.ofCharts old charts).code :=
  RealizedTable.code_extend (A := enlarged) (D := old) charts le square

example (T : RealizedTable 2 3 (discrete.obj Bool))
    (h : endpoint false ≫ T.code = (RealizedTable.ofCharts old charts).code) :
    T.reindex (endpoint false) = RealizedTable.ofCharts old charts :=
  RealizedTable.code_injective ((T.code_reindex _).trans h)

#print axioms isReedyFibration_iff_bisimplex
#print axioms bisimplexMap_id
#print axioms hasSmallFibers_iff_bisimplexId
#print axioms smallReedyDisplay_iff_bisimplex
#print axioms smallReedyDisplay_iff_cartesianBisimplex
#print axioms SmallReedyDisplay.ordinalCharts
#print axioms OrdinalCharts.restrict_extend
#print axioms OrdinalCharts.extend_graph
#print axioms OrdinalCharts.restrict_table
#print axioms OrdinalCharts.extend_table
#print axioms OrdinalTable.Realizable.reindex
#print axioms RealizedTable.ofCharts_reindex
#print axioms RealizedTable.ofCharts_extend
#print axioms bisimplexArrow_comp
#print axioms bisimplexRestriction_mapCell
#print axioms classify_natural
#print axioms classify_bisimplex
#print axioms classify_eq_iff
#print axioms RealizedTable.code_reindex
#print axioms RealizedTable.code_injective
#print axioms RealizedTable.code_extend
#print axioms RealizedTable.ordinalTableOf_code
#print axioms ordinalTableOf_bisimplex
#print axioms ordinalTableOf_locally_realizable
#print axioms RealizedTable.code_eq_iff

private abbrev labeled := RealizedTable.ofCharts old charts
private abbrev ambient := labeled.raiseBound le

-- The same table fits the strict bound 2, but not 1.
example : ambient.Small 2 := labeled.display.small

example : ¬ ambient.Small 1 := by
  intro h
  have hlt := Cardinal.lift_lt.mp (h (m := zeroDegree) (n := zeroDegree) PUnit.unit)
  let x : Fiber old.proj (m := zeroDegree) (n := zeroDegree) PUnit.unit := ⟨PUnit.unit, rfl⟩
  let y := fiberEquiv charts.comparison_isPullback (m := zeroDegree) (n := zeroDegree)
    PUnit.unit x
  exact (Cardinal.mk_ne_zero_iff.mpr ⟨y⟩) (Cardinal.lt_one_iff.mp hlt)

example : ordinalDecode (le_refl 3) (labeled.code ≫ ordinalInclusion 3 le) = ambient := by
  rw [ordinalDecode_inclusion, ordinalDecode, decodeOrdinal_code]

example : ordinalClassify ambient (show ambient.Small 2 from labeled.display.small) =
    labeled.code := rfl

-- At infinite levels the cardinal estimate is independent of the ambient ordinal.
example (μ : Cardinal.{0}) (i j : Degree) :
    Cardinal.mk (((ordinalCodes Cardinal.aleph0 μ).obj i).obj j) ≤
      2 ^ Cardinal.aleph0.{0} :=
  mk_ordinalCodes_le le_rfl i j

#print axioms mk_ordinalCodes_le
#print axioms RealizedTable.raiseBound_proj
#print axioms ordinalInclusion_apply
#print axioms ordinalInclusion_id
#print axioms ordinalInclusion_comp
#print axioms ordinalInclusion_mono
#print axioms ordinalInclusion_isPullback
#print axioms decodeOrdinal_inclusion_display
#print axioms RealizedTable.small_iff
#print axioms ordinalDecode_precomp
#print axioms ordinalDecode_inclusion
#print axioms ordinalDecode_classify
#print axioms ordinalClassify_decode
#print axioms ordinalClassify_reindex
#print axioms lowerCode_precomp
#print axioms lowerCode_classifies
#print axioms decodeOrdinal_lowerCode
#print axioms ordinalTableOf_lowerCode_eq
#print axioms decodeOrdinal_lowerCode_isPullback
