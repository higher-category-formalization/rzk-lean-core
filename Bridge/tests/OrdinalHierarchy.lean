import RzkBridge.OrdinalHierarchy

open CategoryTheory Cardinal
open LeanFormalizations.CompleteSegalSpaces RzkBridge

noncomputable section

-- Choose concrete cardinals. The only assumptions on the levels in
-- these examples are the two still open extension properties.
private abbrev nextBound (κ : Cardinal.{0}) := Order.succ ((2 : Cardinal.{0}) ^ κ)
private abbrev upper := nextBound ℵ₀
private abbrev ambient := nextBound upper
private def size (i : Fin 2) : Cardinal.{0} := if i = 0 then ℵ₀ else upper

private theorem gap (κ : Cardinal.{0}) : (2 : Cardinal.{0}) ^ κ < nextBound κ := Order.lt_succ _

private def stack (e : ExtendsSmallReedyDisplays Cardinal.aleph0.{0})
    (f : ExtendsSmallReedyDisplays upper) : OrdinalHierarchy ambient 2 where
  size := size
  infinite i := by
    unfold size
    split
    · exact le_rfl
    · exact ((cantor _).trans (gap _)).le
  gap {i j} h := by
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    exact gap _
  outer i := by
    unfold size
    split
    · exact (gap _).trans ((cantor _).trans (gap _))
    · exact gap _
  extension i := by
    unfold size
    split
    · exact e
    · exact f

variable (e : ExtendsSmallReedyDisplays Cardinal.aleph0.{0}) (f : ExtendsSmallReedyDisplays upper)
  {X B : BisimplicialSet.{0}}

private theorem lt : (0 : Fin 2) < 1 := by decide

-- Actual codes are sections, and lifting acts by a type morphism.
example (a : (stack e f).Code B 0) :
    (stack e f).decode 1 ((stack e f).lift lt.le a) = (stack e f).decode 0 a :=
  (stack e f).decode_lift lt.le a

-- Start with the identity display and give it actual coordinates.
private theorem small : (1 : Cardinal.{0}) < ℵ₀ := one_lt_aleph0
private abbrev unitTable (B : BisimplicialSet.{0}) :=
  RealizedTable.ofCharts (identityDisplay B small)
    ((identityDisplay B small).ordinalCharts (show ℵ₀ ≤ ambient from
      ((cantor _).trans ((gap _).trans ((cantor _).trans (gap _)))).le))

example (g : X ⟶ B) :
    let T := (unitTable B).raiseBound ((stack e f).le 0)
    let a := (stack e f).name 0 T (unitTable B).display.small
    (stack e f).decode 1 ((stack e f).subst g ((stack e f).lift lt.le a)) = T.reindex g := by
  intro T a
  rw [(stack e f).decode_subst, (stack e f).decode_lift]
  exact congrArg (fun S => RealizedTable.reindex S g) ((stack e f).decode_name T _)

-- A separate code classifies the lower universe itself.
example (g : X ⟶ B) :
    (stack e f).decode 1 ((stack e f).subst g ((stack e f).lower lt B)) = ((stack e f).family 0).U X := by
  rw [(stack e f).subst_lower, (stack e f).decode_lower]

example (M : Semantics.CCTTWithShapes.{1,0,0})
    (s : M.toSplitComprehensionCat = ordinalSplit ambient) :
    Semantics.DecodedUniverses M (s.symm ▸ ordinalComprehension ambient) 2 :=
  (stack e f).decoded M s

example : ¬ ∃ j : Fin 2, (1 : Fin 2) < j := by
  rintro ⟨j, hj⟩
  exact Semantics.DecodedUniverses.noLevelAboveTop (i := (1 : Fin 2)) rfl j hj

#print axioms ordinalSplit
#print axioms RealizedTable.comprehensionSquare
#print axioms ordinalComprehension
#print axioms OrdinalFamily.sections
#print axioms OrdinalFamily.sections_reindex
#print axioms OrdinalFamily.sections_lift
#print axioms OrdinalFamily.ofCharts
#print axioms OrdinalHierarchy.family
#print axioms OrdinalHierarchy.decode_name
#print axioms OrdinalHierarchy.decode_lower
#print axioms OrdinalHierarchy.subst_lower
#print axioms OrdinalHierarchy.lift_id
#print axioms OrdinalHierarchy.lift_comp
#print axioms OrdinalHierarchy.decode_lift
#print axioms OrdinalHierarchy.decode_subst
#print axioms OrdinalHierarchy.subst_lift
#print axioms OrdinalHierarchy.decoded
