import RzkBridge.ReedyClassifiers

open CategoryTheory Functor Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge

private theorem small : (1 : Cardinal.{0}) < 2 := by exact_mod_cast (show (1 : Nat) < 2 by decide)
private noncomputable def namedFalse := namedIdentity small false
private noncomputable def namedTrue := namedIdentity small true

-- These are distinct actual names, even though both projections have
-- singleton fibers and the same smallness bound.
example : namedFalse ≠ namedTrue := fun h =>
  Bool.noConfusion (namedIdentity_injective small Bool h)

example (U : SmallReedyDisplay.{0, 0} (pointContext.{0}) 3)
    (encode : NamedDisplay.{0, 0} 2 (pointContext.{0}) → PointSection U.proj)
    (decode : PointSection U.proj → NamedDisplay.{0, 0} 2 (pointContext.{0})) :
    ¬ Function.LeftInverse decode encode := by
  intro roundTrip
  exact noExactRawClassifier small U (fun _ => True) (fun _ => trivial)
    (fun a _ => encode a) decode (fun a _ => roundTrip a)

private abbrev constantBool : BisimplicialSet.{0} :=
  ((Functor.const Degree : SSet.{0} ⥤ BisimplicialSet.{0}).obj
    ((Functor.const Degree : Type ⥤ SSet.{0}).obj Bool))

private def projection : constantBool ⟶ pointContext.{0} :=
  pointContextIsTerminal.from constantBool

private noncomputable def ordinalFalse : OrdinalFiber projection (m := zeroDegree) (n := zeroDegree) PUnit.unit :=
  (ordinalFiberEquiv projection PUnit.unit).symm ⟨false, rfl⟩

private noncomputable def ordinalTrue : OrdinalFiber projection (m := zeroDegree) (n := zeroDegree) PUnit.unit :=
  (ordinalFiberEquiv projection PUnit.unit).symm ⟨true, rfl⟩

example :
    ((ordinalProjection projection).app zeroDegree).app zeroDegree
      (ordinalTotalPoint projection zeroDegree zeroDegree PUnit.unit ordinalFalse) = PUnit.unit :=
  ordinalProjection_apply _ _ _ _ _

-- Ordinal coordinates preserve both distinct values over the same point.
example :
    ordinalTotalPoint projection zeroDegree zeroDegree PUnit.unit ordinalFalse ≠
      ordinalTotalPoint projection zeroDegree zeroDegree PUnit.unit ordinalTrue := by
  intro equality
  have he := congrArg (((ordinalTotalIso projection).hom.app zeroDegree).app zeroDegree ·) equality
  rw [ordinalTotalIso_apply, ordinalTotalIso_apply] at he
  simp only [ordinalFalse, ordinalTrue, Equiv.apply_symm_apply] at he
  contradiction

#print axioms noExactRawClassifier
#print axioms pointMap_injective
#print axioms ordinalFiber_pullback
#print axioms SmallReedyDisplay.ordinalPresentation
