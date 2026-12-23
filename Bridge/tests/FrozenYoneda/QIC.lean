import QIB
/-! For a general neutral f:a→x, the prefix f(s∧t) is well typed over the
whole square. Prove its two constant faces in the native C1 judgment. Its
other two faces are the *variable* original interval geometrically, not an
endpoint: selecting a forced endpoint there cannot justify the comparison.
This is a prefix test, not the other Yoneda homotopy or extension η. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QIC
abbrev s : IntervalExpr 2 := .coord 0
abbrev t : IntervalExpr 2 := .coord 1
abbrev cut : IntervalExpr 2 := .meet s t
abbrev at0 (e : IntervalExpr 2) : Tope 2 := .le e .zero
abbrev at1 (e : IntervalExpr 2) : Tope 2 := .le .one e
abbrev tuple : ShapeTuple 2 1 := fun _ => cut
abbrev G (l m : Nat) (φ : Tope 2) := (QHU.cv l m).onShapes (fun i : Fin 0 => Fin.elim0 i) φ
private theorem ambient (l m : Nat) (φ : Tope 2) : Valid (G l m φ) := by
  let g := ((QHU.checked l m).valid.snoc ((QHU.checked l m).derives.sigmaPremises.1))
  exact g.onShapes _ _ (by intro _ _ _; rfl)
abbrev evalAt (l : Nat) : Term 2 7 := .eval (QHU.hom l 2) (.var (4 : Fin 7)) tuple
theorem whole (l m : Nat) (φ : Tope 2) : HasType (G l m φ) (evalAt l) (QHU.A l 2) := by
  let g := ambient l m φ
  have f : HasType (G l m φ) (.var (4 : Fin 7)) (.extension (QHU.hom l 2)) := g.variable 4
  exact f.evaluate g (by intro _ _ _; rfl)
private theorem atSrc (l m : Nat) (φ : Tope 2) (h : φ.Entails (at0 cut)) :
    TermEq (G l m φ) (evalAt l) (.var (1 : Fin 7)) (QHU.A l 2) := by
  let g := ambient l m φ
  have f : HasType (G l m φ) (.var (4 : Fin 7)) (.extension (QHU.hom l 2)) := g.variable 4
  exact TermEq.forcePatch (tuple := tuple) f g (by intro _ _ _; rfl) .first h
theorem leftFace (l m : Nat) : TermEq (G l m (at0 s)) (evalAt l) (.var (1 : Fin 7)) (QHU.A l 2) :=
  atSrc l m _ ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))
theorem bottomFace (l m : Nat) : TermEq (G l m (at0 t)) (evalAt l) (.var (1 : Fin 7)) (QHU.A l 2) :=
  atSrc l m _ ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))
theorem rightShape : ShapeEqual (at1 s) cut t :=
  ⟨(Tope.checkEntails_eq_true_iff _ _).mp (by decide),(Tope.checkEntails_eq_true_iff _ _).mp (by decide)⟩
theorem topShape : ShapeEqual (at1 t) cut s :=
  ⟨(Tope.checkEntails_eq_true_iff _ _).mp (by decide),(Tope.checkEntails_eq_true_iff _ _).mp (by decide)⟩
theorem noForcedEndpoint :
    ¬(at1 s).Entails ((at0 cut).or (at1 cut)) ∧
    ¬(at1 t).Entails ((at0 cut).or (at1 cut)) := by
  constructor <;> intro h <;> have e := (Tope.checkEntails_eq_true_iff _ _).mpr h <;> contradiction
#print axioms leftFace
#print axioms bottomFace
#print axioms rightShape
#print axioms noForcedEndpoint
end QIC

