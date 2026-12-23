import QHN
import LeanFormalizations.CompleteSegalSpaces.CoherentNervePoset
import LeanFormalizations.CompleteSegalSpaces.ModelCotensorComparison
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
/-- All fixture assumptions and the observed higher-homotopy behavior are
available simultaneously for this one map, with no assumed CSS axiom. -/
theorem stress (l m : Nat) : IsCompleteSegalSpaceSpec QHM.X ∧
    IsReedyLeftFibration QHM.p ∧ QHM.F.KanComplex ∧
    ∃ (w : QHN.A _⦋0⦌) (hw : (QHN.ev l m).app _ w = QHN.base)
      (α β : QHN.R w), α.homotopyClass ≠ β.homotopyClass ∧
      (QHN.post (QHN.ev l m) hw α).homotopyClass ≠
        (QHN.post (QHN.ev l m) hw β).homotopyClass :=
  ⟨walking_css,QHM.left,QHM.fiberKan,QHN.detected l m⟩
#print axioms stress
end
end QHO
