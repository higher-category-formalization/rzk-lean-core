import RzkCore.ConversionCertificate

/-!
An ordinary β step under guarded application followed by shape β.
The fresh point t is constrained only by t = t. The restriction uses
t = 0, which is not available. The table contains no equality leaves.
-/

open RzkCore
namespace RestrictionComparison

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def Γ : Context := ⟨[.interval], [], []⟩
private def A := Expr.unitType
private def x := Expr.unit
private def t := CubeTerm.var 0
private def face := Tope.eq t .zero
private def R := Expr.restrict A face x
private def gate := Tope.eq t (.var 1)
private def S := Expr.shapePi .interval gate R
private def g := Expr.shapeLam .interval gate x
private def f := Expr.app (.lam A g) x
private def r := Expr.shapeApp f t
private def s := Expr.shapeApp g t
private def v := Expr.app (.lam A (.var 0)) x
private def F (a : Expr) := Expr.coerce (.lam R (.var 0)) A a

private structure Leaf (l : UniverseLimits) where
  goal : Judgment
  valid : Derivable l goal

private def leaves {l : UniverseLimits} (h : l.Allows .zero) : List (Leaf l) := by
  have base : CheckedContext l Γ := .boundedContext rfl .nil
  have baseA : Derivable l (.isType Γ A .zero) := .unitForm base h
  have baseX : Derivable l (.hasType Γ x A) := .unitIntro base h
  have ext : CheckedContext l (Γ.withTerm A) := .extendContext base baseA rfl
  have typed {Δ : Context} (d : CheckedContext l Δ)
      (sc : face.checkScope Δ.cubes = true) :
      Derivable l (.isType Δ R .zero) ∧ Derivable l (.hasType Δ x R) :=
    ⟨.restrictForm (.unitForm d h) ((Derivable.unitIntro d h).assumeFace sc),
      .restrictSelf (.unitForm d h) (.unitIntro d h) sc⟩
  have shape {Δ : Context} (d : CheckedContext l Δ)
      (sc : gate.checkScope (.interval :: Δ.cubes) = true) :
      Derivable l (.isType Δ S .zero) ∧ Derivable l (.hasType Δ g S) := by
    have guardCtx : CheckedContext l (Δ.withCubeGuard .interval gate) :=
      (d.substCube (CubeSubst.weaken .interval Δ.cubes)).assumeFace sc
    have q := typed guardCtx rfl
    exact ⟨.shapeForm d q.1, .shapeLam d q.1 q.2⟩
  have q := typed base rfl
  have p := shape ext rfl
  have inside := typed (show CheckedContext l (Γ.withCubeGuard .interval gate)
    from .boundedContext rfl .nil) rfl
  have arg : CubeTyping Γ.cubes t .interval := .var (i := 0) rfl
  have ok : TopeEntails Γ.cubes Γ.topes (gate.subst (CubeSubst.single arg)) :=
    .eqRefl
  have hf : Derivable l (.hasType Γ f S) :=
    .piApp (A := A) (B := S) (.piLam baseA p.1 p.2) baseX
  have hr : Derivable l (.hasType Γ r R) := .shapeApp arg hf ok
  have xv : Derivable l (.hasType (Γ.withTerm A) (.var 0) A) := .var (i := 0) (A := A) ext rfl
  have hv : Derivable l (.hasType Γ v A) :=
    .piApp (A := A) (B := A) (.piLam baseA (.unitForm ext h) xv) baseX
  have hvr : Derivable l (.hasType Γ v R) :=
    .restrictIntro q.1 hv (.unitEta (hv.assumeFace (φ := face) rfl))
  exact [⟨_, baseA⟩, ⟨_, p.1⟩, ⟨_, p.2⟩, ⟨_, baseX⟩, ⟨_, base⟩, ⟨_, inside.1⟩,
    ⟨_, inside.2⟩, ⟨_, q.1⟩, ⟨_, q.2⟩, ⟨_, hr⟩, ⟨_, hv⟩, ⟨_, hvr⟩,
    ⟨_, baseX.assumeFace (φ := face) rfl⟩]

private def checker : ConversionPremiseChecker Nat where
  check l _ goal n := do
    if h : l.checkLevel .zero = true then
      let leaf ← (leaves (UniverseLimits.checkLevel_sound h))[n]?
      if e : leaf.goal = goal then return .closed (e ▸ leaf.valid)
      else none
    else none

private abbrev Trace := ConversionTrace Nat
private def node (rule : ConversionRule) (children : List Trace) : Trace :=
  .step Γ rule (.ofList children)

private def check := conversionCertifyingChecker checker L
private def beta := node (.piBeta A S g x .zero .zero)
  [.premise 0, .premise 1, .premise 2, .premise 3]
private def point (arg : CubeTerm) :=
  node (.shapeAppCongr .interval gate R f g arg .eqRefl) [beta]
private def shape := node (.shapeBeta .interval gate R x t .zero .eqRefl)
  [.premise 4, .premise 5, .premise 6]
private def compareAtR := node (.termTrans r s x R) [point t, shape]
private def mapped := node (.forgetCongr A face x r x .zero)
  [.premise 0, .premise 7, compareAtR]
private def intro (a : Expr) (i j : Nat) := node (.forgetIntro A face x a .zero)
  [.premise 0, .premise 7, .premise i, .premise j]
private def atA := node (.termTrans (F r) (F x) x A) [mapped, intro x 8 3]

theorem genericComputation : Derivable L (.termEq Γ (F r) x A) :=
  check.sound (c := atA) rfl

-- A distinct comparison proved in the ambient type and reflected into R.
-- The table contains separate proofs of both memberships, no v = x at R.
private def vx := node (.unitEta v) [.premise 10]
private def left := node (.termTrans (F v) v x A) [intro v 11 10, vx]
private def imageEq := node (.termTrans (F v) x (F x) A)
  [left, node (.termSymm (F x) x A) [intro x 8 3]]
private def reflect (i j : Nat) (eq : Trace) := node (.restrictExt A face x v x .zero)
  [.premise 0, .premise 7, .premise i, .premise j, eq]

theorem reflected : Derivable L (.termEq Γ v x R) :=
  check.sound (c := reflect 11 8 imageEq) rfl

-- Same conclusion as genericComputation, but no proof that t = 0.
example : check.verify (.termEq Γ (F r) x A)
    (node (.boundary A x r face .zero .eqRefl) [.premise 0, .premise 12, .premise 9]) = false := rfl

-- A well-sorted argument with unproved guard, then an ill-sorted argument.
example : check.verify (.termEq Γ (.shapeApp f .zero) (.shapeApp g .zero)
    (.restrict A (.eq .zero .zero) x)) (point .zero) = false := rfl
example : check.verify (.termEq Γ (.shapeApp f .star) (.shapeApp g .star)
    (.restrict A (.eq .star .zero) x)) (point .star) = false := rfl

-- The left input is known in R only. A typing of x cannot replace its ambient typing.
example : check.verify (.termEq Γ (F r) r A) (intro r 9 3) = false := rfl
example : check.verify (.termEq Γ (F x) x A) (intro x 3 3) = false := rfl
example : check.verify (.termEq Γ v x R) (reflect 10 8 imageEq) = false := rfl
example : check.verify (.termEq Γ v x R) (reflect 11 3 imageEq) = false := rfl
example : check.verify (.termEq Γ v x R) (reflect 11 8 vx) = false := rfl

-- A different face changes both the restriction and its canonical map.
private def other := Tope.eq t .one
private def otherR := Expr.restrict A other x
private def otherF (a : Expr) := Expr.coerce (.lam otherR (.var 0)) A a

example : check.verify (.termEq Γ (otherF r) (otherF x) A)
    (node (.forgetCongr A other x r x .zero) [.premise 0, .premise 7, compareAtR]) = false := rfl

#print axioms genericComputation
#print axioms reflected

end RestrictionComparison
