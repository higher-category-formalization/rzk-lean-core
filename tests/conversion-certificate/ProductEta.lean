import RzkCore.ConversionCertificate
import Semantics.CoreSoundness

/-!
Closed tests of the two product comparisons. A submitted trace carries
only natural-number leaf indices. The table checks formation, typing and
contexts independently. It contains no equalities or conversion proofs.
Both comparisons must use a β node at the fresh variable.
-/

open RzkCore

namespace ProductEta

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def one : Level := .succ .zero
private def U := Expr.univ .zero
private def f := Expr.var 0

-- Ordinary η at a variable f : U₀ → U₀.
private def Δ : Context := ⟨[], [], []⟩
private def F := Expr.pi U U
private def Γ := Δ.withTerm F
private def X := Γ.withTerm U
private def p := Expr.lam U f.atTermVar
private def body := Expr.app (.var 2) (.var 0)

-- Guarded η at f : (t : 2 | t = u) → U₀ with an outer interval variable u.
private def Ω : Context := ⟨[.interval], [], []⟩
private def face := Tope.eq (.var 0) (.var 1)
private def lifted := Tope.eq (.var 0) (.var 2)
private def S := Expr.shapePi .interval face U
private def Y := Ω.withTerm S
private def Z := Y.withCubeGuard .interval face
private def inner := Z.withCubeGuard .interval lifted
private def sBody := Expr.shapeApp (.var 0) (.var 0)
private def s := Expr.shapeLam .interval face sBody

private structure Leaf (l : UniverseLimits) where
  goal : Judgment
  valid : Derivable l goal

private def ordinary {l : UniverseLimits} (h : l.Allows one)
    (k : l.Allows (.max one one)) : List (Leaf l) := by
  have d : CheckedContext l Δ := .boundedContext rfl .nil
  have du := Derivable.univForm (l := .zero) d h
  have dc : CheckedContext l (Δ.withTerm U) := .extendContext d du rfl
  have form : Derivable l (.isType Δ F (.max one one)) :=
    .piForm du (.univForm dc h) k
  have a : CheckedContext l Γ := .extendContext d form rfl
  have u := Derivable.univForm (l := .zero) a h
  have x : CheckedContext l X := .extendContext a u rfl
  have v := Derivable.univForm (l := .zero) x h
  have xx : CheckedContext l (X.withTerm U) := .extendContext x v rfl
  have neutral : Derivable l (.hasType Γ f F) := .var (A := F) (i := 0) a rfl
  have x0 : Derivable l (.hasType X (.var 0) U) := .var (A := U) x rfl
  have x1 : Derivable l (.hasType X (.var 1) F) := .var (A := F) x rfl
  have app : Derivable l (.hasType X f.atTermVar U) :=
    .piApp (A := U) (B := U) x1 x0
  have abstraction : Derivable l (.hasType Γ p F) := .piLam u v app
  have y : Derivable l (.hasType (X.withTerm U) body U) :=
    .piApp (A := U) (B := U) (.var (A := F) (i := 2) xx rfl) (.var (A := U) (i := 0) xx rfl)
  exact [⟨_, u⟩, ⟨_, v⟩, ⟨_, abstraction⟩, ⟨_, neutral⟩,
    ⟨_, .univForm (l := .zero) xx h⟩, ⟨_, y⟩, ⟨_, x0⟩]

private def guarded {l : UniverseLimits} (h : l.Allows one) : List (Leaf l) := by
  have base : CheckedContext l Ω := .boundedContext rfl .nil
  have ext : CheckedContext l (Ω.withCubeGuard .interval face) := .boundedContext rfl .nil
  have form : Derivable l (.isType Ω S one) := .shapeForm base (.univForm ext h)
  have y : CheckedContext l Y := .extendContext base form rfl
  have z : CheckedContext l Z :=
    (y.substCube (CubeSubst.weaken .interval Y.cubes)).assumeFace (φ := face) rfl
  have zz : CheckedContext l inner :=
    (z.substCube (CubeSubst.weaken .interval Z.cubes)).assumeFace (φ := lifted) rfl
  have neutral : Derivable l (.hasType Y f S) := .var (i := 0) (A := S) y rfl
  have a : Derivable l (.hasType Z sBody U) :=
    .shapeApp (J := .interval) (guard := lifted) (A := U) (.var (i := 0) rfl)
      (.var (A := .shapePi .interval lifted U) (i := 0) z rfl) (.assume (.head _))
  have b : Derivable l (.hasType inner sBody U) :=
    .shapeApp (J := .interval) (guard := .eq (.var 0) (.var 3)) (A := U) (.var (i := 0) rfl)
      (.var (A := .shapePi .interval (.eq (.var 0) (.var 3)) U) (i := 0) zz rfl)
      (.assume (.head _))
  have u := Derivable.univForm (l := .zero) z h
  have abstraction : Derivable l (.hasType Y s S) := .shapeLam y u a
  exact [⟨_, u⟩, ⟨_, abstraction⟩, ⟨_, neutral⟩, ⟨_, z⟩, ⟨_, .univForm (l := .zero) zz h⟩,
    ⟨_, b⟩]

private def checker : ConversionPremiseChecker Nat where
  check l _ goal n := do
    if h : l.checkLevel one = true ∧ l.checkLevel (.max one one) = true then
      let a := UniverseLimits.checkLevel_sound h.1
      let b := UniverseLimits.checkLevel_sound h.2
      let leaf ← (ordinary a b ++ guarded a)[n]?
      if e : leaf.goal = goal then return .closed (e ▸ leaf.valid)
      else none
    else none

private abbrev Trace := ConversionTrace Nat
private def node (ctx : Context) (rule : ConversionRule) (children : List Trace) : Trace :=
  .step ctx rule (.ofList children)

private def beta := node X (.piBeta U U body (.var 0) one one)
  [.premise 1, .premise 4, .premise 5, .premise 6]
private def piTrace (eq : Trace) := node Γ (.piEta U U p f one one)
  [.premise 0, .premise 1, .premise 2, .premise 3, eq]

private def sbeta (arg : CubeTerm) (guard : Tope) (cert : TopeCert) :=
  node Z (.shapeBeta .interval guard U sBody arg one cert)
    [.premise 10, .premise 11, .premise 12]
private def actual := sbeta (.var 0) lifted (.assume 0)
private def shapeTrace (eq : Trace) := node Y (.shapeEta .interval face U s f one)
  [.premise 7, .premise 8, .premise 9, eq]

private def check := conversionCertifyingChecker checker L

theorem ordinaryEta : Derivable L (.termEq Γ p f F) :=
  check.sound (c := piTrace beta) rfl

theorem guardedEta : Derivable L (.termEq Y s f S) :=
  check.sound (c := shapeTrace actual) rfl

-- The alternate argument is well sorted and satisfies the lifted guard.
-- Its β proof is valid on its own. The η step still requires index zero.
private def other := sbeta (.var 1) lifted .eqRefl

example : check.verify (.termEq Z
    (.shapeApp (.shapeLam .interval lifted sBody) (.var 1))
    (.shapeApp f (.var 1)) U) other = true := rfl
example : check.verify (.termEq Y s f S) (shapeTrace other) = false := rfl
example : check.verify (.termEq Y s f S)
    (shapeTrace (sbeta (.var 0) lifted .eqRefl)) = false := rfl
example : check.verify (.termEq Y s f S)
    (shapeTrace (sbeta (.var 0) face (.assume 0))) = false := rfl
example : check.verify (.termEq Y s f (.shapePi .interval .top U))
    (shapeTrace actual) = false := rfl
example : check.verify (.termEq Y s f S)
    (node Y (.shapeEta .interval face U s f one) [.premise 7, .premise 8, .premise 9]) =
    false := rfl
example : check.verify (.termEq Γ p f F)
    (node Γ (.piEta U U p f one one) [.premise 0, .premise 1, .premise 2, beta]) = false := rfl
example : check.verify (.termEq Γ p f F) (piTrace (.premise 3)) = false := rfl
example : check.verify (.termEq Γ p f (.pi U .unitType)) (piTrace beta) = false := rfl
example : check.verify (.termEq Γ f p F) (piTrace beta) = false := rfl
example : (conversionCertifyingChecker checker { L with height := 1 }).verify
    (.termEq Γ p f F) (piTrace beta) = false := rfl

private def identityMap := Expr.lam U (.var 0)

theorem instantiated : Derivable L (.termEq Δ
    (.lam U (.app identityMap (.var 0))) identityMap F) := by
  have base : CheckedContext L Δ := .boundedContext rfl .nil
  have u := Derivable.univForm (l := .zero) base ⟨trivial, by decide⟩
  have x : CheckedContext L (Δ.withTerm U) := .extendContext base u rfl
  have arg : Derivable L (.hasType Δ identityMap F) :=
    .piLam u (.univForm x ⟨trivial, by decide⟩) (.var (A := U) (i := 0) x rfl)
  exact ordinaryEta.substTerm (CheckedTermSubst.single arg rfl)

private def zero : CubeSubst [] Y.cubes := .single CubeTyping.zero

theorem specialized : Derivable L (.termEq (Y.substCube zero)
    (.shapeLam .interval (.eq (.var 0) .zero) sBody) f
    (.shapePi .interval (.eq (.var 0) .zero) U)) :=
  guardedEta.substCube zero

example : Derivable L (.termEq (Y.withFace (.eq (.var 0) .zero)) s f S) :=
  guardedEta.assumeFace (φ := .eq (.var 0) .zero) rfl

#print axioms ordinaryEta
#print axioms guardedEta
#print axioms instantiated
#print axioms specialized
#print axioms verifyConversion_sound
#print axioms Derivable.no_univ_self
#print axioms Semantics.Initial.Presentation.sound

end ProductEta
