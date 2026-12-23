import QIH
/-! The neutral-arrow square asks an existing functionality lane for no new
global theorem. Express each missing judgment as the action of two typed
open substitutions on ONE already checked single-coordinate observation.
All map premises and all ordinary variable equalities are constructed. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QII
abbrev src (l m : Nat) := (QIH.V l m).domain 1 .top
abbrev sh (r : IntervalExpr 2) : ShapeTuple 2 1 := fun _ => r
abbrev rm (r : IntervalExpr 2) : RawMap 1 7 2 7 := shapeMap (sh r) 7
private theorem vg (l m : Nat) : Valid (QIH.V l m) :=
  (QHU.checked l m).valid.snoc (QHU.checked l m).derives.sigmaPremises.1
theorem observation (l m : Nat) : CheckedTyping (src l m) (QHU.ft l) (QHU.A l 1) := by
  let g := (vg l m).domain (arity := 1) .top
  have f : HasType (src l m) (.var (4 : Fin 7)) (.extension (QHU.hom l 1)) := g.variable 4
  exact ⟨g,f.evaluate g (by intro _ _ _; rfl)⟩
theorem action (l : Nat) (r : IntervalExpr 2) :
    (QHU.ft l).subst (rm r) = QIH.fAt l r := by rfl
theorem codomain (l : Nat) (r : IntervalExpr 2) :
    (QHU.A l 1).subst (rm r) = QHU.A l 2 := rfl
theorem proper (l m : Nat) (φ : Tope 2) (r : IntervalExpr 2) :
    OpenMap (src l m) (QIH.G l m φ) (rm r) := by
  let p := OpenMap.onShapes (observation l m).valid (sh r) φ (by intro _ _ _; rfl)
  exact p
structure PairData (l m : Nat) (φ : Tope 2) (r z : IntervalExpr 2) : Prop where
  left : OpenMap (src l m) (QIH.G l m φ) (rm r)
  right : OpenMap (src l m) (QIH.G l m φ) (rm z)
  shapes : ∀ j, ShapeEqual φ ((sh r) j) ((sh z) j)
  variables : ∀ i, TermEq (QIH.G l m φ) ((rm r).variables i) ((rm z).variables i)
    (((src l m).lookup i).type.subst (rm r))
theorem pair (l m : Nat) (φ : Tope 2) (r z : IntervalExpr 2) (h : ShapeEqual φ r z) : PairData l m φ r z := by
  let a := proper l m φ r
  exact ⟨a,proper l m φ z, fun _ => h, fun i => .refl (a.images i)⟩
/-- This is the required INSTANCE of the functionality interface, not an
assumption in QIH's equivalence or a claim to implement generic #1738. -/
def FunForOneObservation (l m : Nat) : Prop :=
  ∀ φ r z, PairData l m φ r z → TermEq (QIH.G l m φ) ((QHU.ft l).subst (rm r))
      ((QHU.ft l).subst (rm z)) ((QHU.A l 1).subst (rm r))
theorem fromFunctionality (l m : Nat) (h : FunForOneObservation l m) :
    CheckedTyping (QIH.V l m) (QIH.term l) (.extension (QIH.sq l)) := by
  apply QIH.sufficient; constructor
  · have e := h _ _ _ (pair l m _ _ _ QIC.rightShape)
    rw [action,action,codomain] at e
    exact e
  · have e := h _ _ _ (pair l m _ _ _ QIC.topShape)
    rw [action,action,codomain] at e
    exact e
#print axioms observation
#print axioms proper
#print axioms fromFunctionality
end QII

