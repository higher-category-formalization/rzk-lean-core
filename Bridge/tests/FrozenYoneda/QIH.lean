import QIG
/-! Exact obstruction for the candidate uncurried square with *arbitrary*
neutral f. The target, body and all four labeled faces are fixed: for THIS
candidate two variable-face conversion judgments are necessary and sufficient.
This is not an impossibility theorem for Yoneda, its converse, or alternative
square bodies. No new equality constructor is postulated. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QIH
open QIC (s t cut at0 at1)
abbrev V (l m : Nat) := QHU.cv l m
abbrev G (l m : Nat) (θ : Tope 2) := (V l m).onShapes (ShapeTuple.weaken 0 2) θ
abbrev fAt (l : Nat) (r : IntervalExpr 2) : Term 2 7 := .eval (QHU.hom l 2) (.var (4 : Fin 7)) (fun _ => r)
abbrev a {k : Nat} : Term k 7 := .var (1 : Fin 7)
abbrev idL (l : Nat) := PlainHom.label (QHU.A l 2) a a
abbrev idAt (l : Nat) (r : IntervalExpr 2) : Term 2 7 := .eval (idL l) (.abs (idL l) a) (fun _ => r)
abbrev ps (l : Nat) : PatchList 2 7 :=
  .cons (at0 s) (idAt l t) (.cons (at1 s) (fAt l t) (.cons (at0 t) a (.cons (at1 t) (fAt l s) .nil)))
abbrev sq (l : Nat) : Label 0 7 2 l := .mk 2 .top (QHU.A l 2) (ps l) .plain
abbrev term (l : Nat) : Term 0 7 := .abs (sq l) (fAt l cut)
abbrev Eq (l m : Nat) (φ : Tope 2) (x y : Term 2 7) := TermEq (G l m φ) x y (QHU.A l 2)
def variableFaces (l m : Nat) : Prop :=
  Eq l m (at1 s) (fAt l cut) (fAt l t) ∧ Eq l m (at1 t) (fAt l cut) (fAt l s)
private theorem validV (l m : Nat) : Valid (V l m) :=
  (QHU.checked l m).valid.snoc (QHU.checked l m).derives.sigmaPremises.1
private theorem valid (l m : Nat) (θ : Tope 2) : Valid (G l m θ) :=
  (validV l m).onShapes _ _ (by intro _ _ _; rfl)
private theorem sz (l m : Nat) (θ : Tope 2) : QIC.G l m θ = G l m θ := by
  have q : (fun i : Fin 0 => (Fin.elim0 i : IntervalExpr 2)) = ShapeTuple.weaken 0 2 := funext (fun i => Fin.elim0 i)
  exact congrArg (fun σ => (V l m).onShapes σ θ) q
private theorem restrictEq {l m : Nat} {φ ψ : Tope 2} {x y : Term 2 7}
    (hp : φ.Entails ψ) (h : Eq l m ψ x y) : Eq l m φ x y := by
  let I : RawMap 2 7 2 7 := Substitution.identity (root 2 7)
  let v := valid l m φ
  have i : ∀ j, HasType (G l m φ) (I.variables j) (((G l m ψ).lookup j).type.subst I) := by
    intro j
    rw (config := {transparency := .default}) [show I = Substitution.identity (root 2 7) from rfl,Substitution.variables_identity,Ty.subst_id]
    exact v.variable j
  have f : Guarded (G l m ψ) (G l m φ) I := by
    change φ.Entails (ψ.subst (ShapeTuple.id 2))
    rw [Tope.subst_id]; exact hp
  have e := h.subst (show OpenMap (G l m ψ) (G l m φ) I from ⟨f,fun j => (i j).formation,i⟩)
  simpa only [I,Tm.subst_id,Ty.subst_id] using e
private theorem idBeta (l m : Nat) (θ : Tope 2) (r : IntervalExpr 2) : Eq l m θ (idAt l r) a := by
  let g := valid l m θ
  have aT : HasType (G l m θ) a (QHU.A l 2) := g.variable 1
  have aD := aT.weakenShapes (arity := 1) .top
  exact TermEq.computeAbs (tuple := fun _ => r) (QHY.constantAbs aD) aD g (by intro _ _ _; rfl)
private theorem reflGuard {k : Nat} {a : Tope k} : a.Entails a := fun _ _ h => h
private theorem L {k : Nat} {a b : Tope k} : (a.and b).Entails a := fun _ _ h => (Bool.and_eq_true_iff.mp h).1
private theorem R {k : Nat} {a b : Tope k} : (a.and b).Entails b := fun _ _ h => (Bool.and_eq_true_iff.mp h).2
theorem sufficient (l m : Nat) (c : variableFaces l m) : CheckedTyping (V l m) (term l) (.extension (sq l)) := by
  let D := (V l m).domain 2 .top
  have b := QIC.whole l m D.guard
  rw [sz] at b
  have hf : ∀ {i ψ v θ}, PatchAt (ps l) i ψ v → θ.Entails ψ → Eq l m θ (fAt l cut) v := by
    intro i ψ v θ p h
    cases p with
    | first =>
      have left := QIC.leftFace l m
      rw [sz] at left
      have e := restrictEq h left
      let be := idBeta l m θ t
      exact .trans e.typings.1 be.typings.1 e (.symm be.typings.2 be.typings.1 be)
    | next p => cases p with
      | first => exact restrictEq h c.1
      | next p => cases p with
        | first =>
          have bottom := QIC.bottomFace l m
          rw [sz] at bottom
          exact restrictEq h bottom
        | next p => cases p with
          | first => exact restrictEq h c.2
          | next p => cases p
  have p : ∀ {i ψ v}, PatchAt (ps l) i ψ v → TermEq (D.restrict ψ) (fAt l cut) v (QHU.A l 2) := fun {_ _ _} hi => hf hi R
  have w : Form (V l m) (.extension (sq l)) := by
    apply Form.extension b.formation
    · intro i ψ v hp; exact (p hp).typings.2
    · intro i j ψ χ v z _ hi hj
      let Θ := (D.restrict ψ).restrict χ
      have a := hf (θ := Θ.guard) hi (fun n d hh => R n d (L n d hh))
      have b' := hf (θ := Θ.guard) hj R
      exact .trans a.typings.2 b'.typings.2 (.symm a.typings.2 a.typings.1 a) b'
    · exact .plain
  exact ⟨validV l m,.abs w b p .plain⟩
def Agrees {k n : Nat} (Γ : Block k n) : Term k n → Prop
  | .abs (.mk d ψ B ps _) body =>
      ∀ {i face value}, PatchAt ps i face value → TermEq ((Γ.domain d ψ).restrict face) body value B
  | _ => True
theorem invert {k n u : Nat} {Γ : Block k n} {z : Term k n} {T : TypeAt k n u} (h : HasType Γ z T) : Agrees Γ z :=
  match h with
  | .abs _ _ p _ => p
  | .convert h _ _ => invert h
  | .var .. => True.intro
  | .star .. => True.intro
  | .line .. => True.intro
  | .quote .. => True.intro
  | .up .. => True.intro
  | .down .. => True.intro
  | .lam .. => True.intro
  | .app .. => True.intro
  | .pair .. => True.intro
  | .fst .. => True.intro
  | .snd .. => True.intro
  | .eval .. => True.intro
  | .identityRefl .. => True.intro
  | .j .. => True.intro
termination_by structural h
theorem necessary (l m : Nat) (h : CheckedTyping (V l m) (term l) (.extension (sq l))) : variableFaces l m := by
  let D := (V l m).domain 2 .top
  have d : ∀ φ : Tope 2, φ.Entails (D.restrict φ).guard := fun φ n c h => Bool.and_eq_true_iff.mpr ⟨rfl,h⟩
  have p : ∀ {i ψ v}, PatchAt (ps l) i ψ v → TermEq (D.restrict ψ) (fAt l cut) v (QHU.A l 2) := invert h.derives
  exact ⟨restrictEq (d (at1 s)) (p (.next .first)),
         restrictEq (d (at1 t)) (p (.next (.next (.next .first))))⟩
theorem exactCriterion (l m : Nat) : CheckedTyping (V l m) (term l) (.extension (sq l)) ↔ variableFaces l m :=
  ⟨necessary l m,sufficient l m⟩
#print axioms exactCriterion
end QIH

