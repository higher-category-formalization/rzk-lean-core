import QIF
/-! Unreduced §8 uncurried representable lift at the identity.
Write each patch in source form: (id a)(s), f(s), a, f(t), with
f=λi.g(line i). In particular f at a variable coordinate uses
extension β on the whole cube, not a forced endpoint. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QIG
open QIF (A H atm valid typed)
private theorem gr {k : Nat} (l : Nat) (φ : Tope k) {r z : IntervalExpr k} (h : ShapeEqual φ r z) :
    TermEq (H l k φ) (atm l r) (atm l z) (A l k) := by
  let g := valid l k φ
  have fn : HasType (H l k φ) (.var (1 : Fin 2)) (.pi (QIF.b l k)) := g.variable 1
  exact TermEq.applyCongr g (.refl fn) (.line (.line .marked) (.line .marked) h)
private theorem under {k : Nat} {φ ψ : Tope k} {r z : IntervalExpr k} (hf : φ.Entails ψ)
    (h : ShapeEqual ψ r z) : ShapeEqual φ r z :=
  ⟨(fun n c hh => h.1 n c (hf n c hh)),fun n c hh => h.2 n c (hf n c hh)⟩
private theorem L {k : Nat} {a b : Tope k} : (a.and b).Entails a := fun _ _ h => (Bool.and_eq_true_iff.mp h).1
private theorem R {k : Nat} {a b : Tope k} : (a.and b).Entails b := fun _ _ h => (Bool.and_eq_true_iff.mp h).2
private theorem introSquare {k d : Nat} (l : Nat) (φ : Tope k)
    (body : Term (k+d) 2) (ps : PatchList (k+d) 2)
    (ht : ∀ θ, HasType (H l (k+d) θ) body (A l (k+d)))
    (hf : ∀ {i ψ v θ}, PatchAt ps i ψ v → θ.Entails ψ → TermEq (H l (k+d) θ) body v (A l (k+d))) :
    HasType (H l k φ) (.abs (.mk d .top (A l (k+d)) ps .plain) body) (.extension (.mk d .top (A l (k+d)) ps .plain)) := by
  let D := (H l k φ).domain d .top
  have u : HasType D body (A l (k+d)) := ht D.guard
  have p : ∀ {i ψ v}, PatchAt ps i ψ v → TermEq (D.restrict ψ) body v (A l (k+d)) :=
    fun {_ _ _} hp => hf hp R
  apply HasType.abs _ u p .plain
  apply Form.extension u.formation
  · intro i ψ v hp; exact (p hp).typings.2
  · intro i j ψ χ v z _ hi hj
    let Θ := (D.restrict ψ).restrict χ
    have a := hf (θ := Θ.guard) hi (fun n c hh => R n c (L n c hh))
    have b := hf (θ := Θ.guard) hj R
    exact .trans a.typings.2 b.typings.2 (.symm a.typings.2 a.typings.1 a) b
  · exact .plain
abbrev label (l : Nat) (z : IntervalExpr 2) := PlainHom.label (A l 2) (atm l .zero) (atm l z)
abbrev fresh : IntervalExpr 3 := .coord (Fin.last 2)
def f (l : Nat) : Term 2 2 := .abs (label l .one) (atm l fresh)
def ident (l : Nat) : Term 2 2 := .abs (label l .zero) (atm l .zero)
private theorem ft (l : Nat) (φ : Tope 2) : HasType (H l 2 φ) (f l) (.extension (label l .one)) := by
  apply introSquare (k := 2) (d := 1) l φ (atm l fresh) _ (fun θ => typed l 3 θ _)
  intro i ψ v θ h p
  cases h with
  | first => exact gr l θ (under p ⟨(Tope.checkEntails_eq_true_iff _ _).mp (by decide),(Tope.checkEntails_eq_true_iff _ _).mp (by decide)⟩)
  | next h => cases h with
    | first => exact gr l θ (under p ⟨(Tope.checkEntails_eq_true_iff _ _).mp (by decide),(Tope.checkEntails_eq_true_iff _ _).mp (by decide)⟩)
    | next h => cases h
private theorem it (l : Nat) (φ : Tope 2) : HasType (H l 2 φ) (ident l) (.extension (label l .zero)) := by
  apply introSquare (k := 2) (d := 1) l φ (atm l .zero) _ (fun θ => typed l 3 θ _)
  intro i ψ v θ h p
  cases h with
  | first => exact .refl (typed l 3 θ _)
  | next h => cases h with
    | first => exact .refl (typed l 3 θ _)
    | next h => cases h
abbrev evf (l : Nat) (r : IntervalExpr 2) : Term 2 2 := .eval (label l .one) (f l) (fun _ => r)
abbrev evi (l : Nat) (r : IntervalExpr 2) : Term 2 2 := .eval (label l .zero) (ident l) (fun _ => r)
theorem betaF (l : Nat) (φ : Tope 2) (r : IntervalExpr 2) : TermEq (H l 2 φ) (evf l r) (atm l r) (A l 2) :=
  TermEq.computeAbs (tuple := fun _ => r) (ft l φ) (typed l 3 _ _) (valid l 2 φ) (by intro _ _ _; rfl)
theorem betaI (l : Nat) (φ : Tope 2) (r : IntervalExpr 2) : TermEq (H l 2 φ) (evi l r) (atm l .zero) (A l 2) :=
  TermEq.computeAbs (tuple := fun _ => r) (it l φ) (typed l 3 _ _) (valid l 2 φ) (by intro _ _ _; rfl)
abbrev ps (l : Nat) : PatchList 2 2 :=
  .cons (QIC.at0 QIC.s) (evi l QIC.t)
  (.cons (QIC.at1 QIC.s) (evf l QIC.t)
  (.cons (QIC.at0 QIC.t) (atm l .zero)
  (.cons (QIC.at1 QIC.t) (evf l QIC.s) .nil)))
abbrev sq (l : Nat) : Label 0 2 2 l := .mk 2 .top (A l 2) (ps l) .plain
abbrev term (l : Nat) : Term 0 2 := .abs (sq l) (atm l QIC.cut)
private theorem bridge {k n d : Nat} {Γ : Block k n} {A : TypeAt k n d} {x v y : Term k n}
    (a : TermEq Γ x v A) (b : TermEq Γ y v A) : TermEq Γ x y A :=
  .trans a.typings.1 b.typings.1 a (.symm b.typings.2 b.typings.1 b)
theorem checked (l : Nat) : CheckedTyping (H l 0 .top) (term l) (.extension (sq l)) := by
  refine ⟨valid l 0 .top,introSquare (k := 0) (d := 2) l .top (atm l QIC.cut) (ps l) (fun θ => typed l 2 θ _) ?_⟩
  intro i ψ v θ h p
  cases h with
  | first => exact bridge (gr l θ (under p ⟨(Tope.checkEntails_eq_true_iff _ _).mp (by decide),(Tope.checkEntails_eq_true_iff _ _).mp (by decide)⟩)) (betaI l θ _)
  | next h => cases h with
    | first => exact bridge (gr l θ (under p QIC.rightShape)) (betaF l θ _)
    | next h => cases h with
      | first => exact gr l θ (under p ⟨(Tope.checkEntails_eq_true_iff _ _).mp (by decide),(Tope.checkEntails_eq_true_iff _ _).mp (by decide)⟩)
      | next h => cases h with
        | first => exact bridge (gr l θ (under p QIC.topShape)) (betaF l θ _)
        | next h => cases h
#print axioms checked
end QIG

