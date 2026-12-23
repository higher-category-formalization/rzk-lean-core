import QIC
/-! A genuine non-constant class in which the strict four-faced §8
uncurried square for id and f *is* representable in the frozen C1 judgment.
The input is an arbitrary ordinary neutral g:Marked → A, giving
f(t)=g(line t); this never assumes arbitrary neutral plain homs have that
presentation. The face equations use marked-line congruence under g. -/
open RzkCore.C1 RzkCore.C1.Judgment RzkSource.C1
namespace QIF
abbrev A (l k : Nat) : TypeAt k 2 l := .el l (.var (0 : Fin 2))
abbrev b (l k : Nat) := Binder.mk (.marked : TypeAt k 2 0) (.el l (.var (0 : Fin 3)))
abbrev H (l : Nat) (k : Nat) (φ : Tope k) : Block k 2 :=
  ((Block.empty φ).snoc (.universe l)).snoc (.pi (.mk .marked (.el l (.var (0 : Fin 2)))))
abbrev atm (l : Nat) {k : Nat} (r : IntervalExpr k) : Term k 2 :=
  .app (b l k) (.var (1 : Fin 2)) (.line r)
theorem valid (l k : Nat) (φ : Tope k) : Valid (H l k φ) := by
  let h : Valid ((Block.empty φ).snoc (.universe l)) := .snoc .empty .universe
  have z := h.snoc (A := (.marked : TypeAt k 1 0)) .marked
  exact .snoc h (.pi .marked (.el (z.variable (0 : Fin 2))))
theorem typed (l k : Nat) (φ : Tope k) (r : IntervalExpr k) : HasType (H l k φ) (atm l r) (A l k) := by
  let g := valid l k φ
  have fn : HasType (H l k φ) (.var (1 : Fin 2)) (.pi (b l k)) := g.variable 1
  exact fn.apply g (.line .marked)
theorem along (l : Nat) (φ : Tope 2) {r z : IntervalExpr 2} (h : ShapeEqual φ r z) :
    TermEq (H l 2 φ) (atm l r) (atm l z) (A l 2) := by
  let g := valid l 2 φ
  have fn : HasType (H l 2 φ) (.var (1 : Fin 2)) (.pi (b l 2)) := g.variable 1
  exact TermEq.applyCongr g (.refl fn) (.line (.line .marked) (.line .marked) h)
abbrev patches (l : Nat) : PatchList 2 2 :=
  .cons (QIC.at0 QIC.s) (atm l .zero)
  (.cons (QIC.at1 QIC.s) (atm l QIC.t)
  (.cons (QIC.at0 QIC.t) (atm l .zero)
  (.cons (QIC.at1 QIC.t) (atm l QIC.s) .nil)))
abbrev sq (l : Nat) : Label 0 2 2 l := .mk 2 .top (A l 2) (patches l) .plain
abbrev term (l : Nat) : Term 0 2 := .abs (sq l) (atm l QIC.cut)
private theorem under {φ ψ : Tope 2} {r z : IntervalExpr 2} (hf : φ.Entails ψ)
    (h : ShapeEqual ψ r z) : ShapeEqual φ r z :=
  ⟨(fun n c hh => h.1 n c (hf n c hh)),fun n c hh => h.2 n c (hf n c hh)⟩
private theorem zeroS : ShapeEqual (QIC.at0 QIC.s) QIC.cut .zero :=
  ⟨(Tope.checkEntails_eq_true_iff _ _).mp (by decide),(Tope.checkEntails_eq_true_iff _ _).mp (by decide)⟩
private theorem zeroT : ShapeEqual (QIC.at0 QIC.t) QIC.cut .zero :=
  ⟨(Tope.checkEntails_eq_true_iff _ _).mp (by decide),(Tope.checkEntails_eq_true_iff _ _).mp (by decide)⟩
private theorem face (l : Nat) {i : Nat} {ψ φ : Tope 2} {v : Term 2 2}
    (p : PatchAt (patches l) i ψ v) (h : φ.Entails ψ) :
    TermEq (H l 2 φ) (atm l QIC.cut) v (A l 2) := by
  cases p with
  | first => exact along l φ (under h zeroS)
  | next p => cases p with
              | first => exact along l φ (under h QIC.rightShape)
              | next p => cases p with
                | first => exact along l φ (under h zeroT)
                | next p => cases p with
                  | first => exact along l φ (under h QIC.topShape)
                  | next p => cases p
private theorem left {a b : Tope 2} : (a.and b).Entails a := fun _ _ h => (Bool.and_eq_true_iff.mp h).1
private theorem right {a b : Tope 2} : (a.and b).Entails b := fun _ _ h => (Bool.and_eq_true_iff.mp h).2
theorem square (l : Nat) : CheckedTyping (H l 0 .top) (term l) (.extension (sq l)) := by
  let D := (H l 0 .top).domain 2 .top
  have ht : HasType D (atm l QIC.cut) (A l 2) := typed l 2 D.guard _
  have p : ∀ {i ψ v}, PatchAt (patches l) i ψ v → TermEq (D.restrict ψ) (atm l QIC.cut) v (A l 2) :=
    fun {_ _ _} hp => face l hp right
  have w : Form (H l 0 .top) (.extension (sq l)) := by
    apply Form.extension ht.formation
    · intro i ψ v hp; exact (p hp).typings.2
    · intro i j ψ χ v z _ hi hj
      let Θ := (D.restrict ψ).restrict χ
      have a := face (φ := Θ.guard) l hi (fun n c hh => right n c (left n c hh))
      have b' := face (φ := Θ.guard) l hj right
      exact .trans a.typings.2 b'.typings.2 (.symm a.typings.2 a.typings.1 a) b'
    · exact .plain
  exact ⟨valid l 0 .top,.abs w ht p .plain⟩
#print axioms square
end QIF

