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
