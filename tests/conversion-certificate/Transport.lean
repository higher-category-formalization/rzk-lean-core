import RzkCore.ConversionCertificate
import Semantics.CoreSoundness

/-!
Closed formation and introduction leaves are checked Lean derivations.
The trace must reconstruct the β comparison, equality of codes, transport
and the exact unchanged term. No normalization of the goal is assumed.
-/
open RzkCore

namespace TransportTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def Γ : Context := ⟨[.interval], [], []⟩
private def k : Level := .max .zero .zero
private def F := Expr.pi .unitType .unitType
private def S := Expr.sigma .unitType .unitType
private def f := Expr.lam .unitType (.var 0)
private def p := Expr.pair .unit .unit
private def redex (T : Expr) := Expr.app (.lam .unitType T) .unit

private structure Leaf where
  goal : Judgment
  checked : ∀ {l : UniverseLimits}, l.Allows .zero → l.Allows k →
    l.Allows (.succ k) → Derivable l goal

private def checker : ConversionPremiseChecker Leaf where
  check l _ goal leaf :=
    if h : leaf.goal = goal ∧ l.checkLevel .zero = true ∧ l.checkLevel k = true ∧
        l.checkLevel (.succ k) = true then
      some (.closed (h.1 ▸ leaf.checked (UniverseLimits.checkLevel_sound h.2.1)
        (UniverseLimits.checkLevel_sound h.2.2.1) (UniverseLimits.checkLevel_sound h.2.2.2)))
    else none

private abbrev Trace := ConversionTrace Leaf
private def node (rule : ConversionRule) (args : List Trace) : Trace :=
  .step Γ rule (.ofList args)

private theorem base {l} : CheckedContext l Γ := .boundedContext rfl .nil
private theorem ext {l : UniverseLimits} (lo : l.Allows .zero) :
    CheckedContext l (Γ.withTerm .unitType) := .extendContext base (.unitForm base lo) rfl

private theorem formed {l : UniverseLimits} {Δ : Context} (lo : l.Allows .zero)
    (lk : l.Allows k) (g : CheckedContext l Δ) (T : Expr) (h : T = F ∨ T = S) :
    Derivable l (.isType Δ T k) := by
  have u := Derivable.unitForm g lo
  have v := Derivable.unitForm (.extendContext g u rfl) lo
  rcases h with rfl | rfl
  · exact .piForm u v lk
  · exact .sigmaForm u v lk

private def equality (T : Expr) (h : T = F ∨ T = S) : Trace :=
  let dom : Leaf := ⟨.isType Γ .unitType .zero, fun lo _ _ => .unitForm base lo⟩
  let cod : Leaf := ⟨.isType (Γ.withTerm .unitType) (.univ k) (.succ k),
    fun lo _ hi => .univForm (ext lo) hi⟩
  let body : Leaf := ⟨.hasType (Γ.withTerm .unitType) T (.univ k), fun lo lk _ =>
    .memberOfType (formed lo lk (ext lo) T h)⟩
  let arg : Leaf := ⟨.hasType Γ .unit .unitType, fun lo _ _ => .unitIntro base lo⟩
  let a : Leaf := ⟨.isType Γ T k, fun lo lk _ => formed lo lk base T h⟩
  let b : Leaf := ⟨.isType Γ (redex T) k, fun lo lk hi =>
    .typeOfMember (.piApp (.piLam (dom.checked lo lk hi) (cod.checked lo lk hi)
      (body.checked lo lk hi)) (arg.checked lo lk hi)) lk⟩
  let beta := node (.piBeta .unitType (.univ k) T .unit .zero (.succ k))
    [.premise dom, .premise cod, .premise body, .premise arg]
  node (.codeCongr T (redex T) k) [.premise a, .premise b, node (.termSymm (redex T) T (.univ k)) [beta]]

private def fn : Trace := .premise ⟨.hasType Γ f F, fun lo _ _ =>
  .piLam (.unitForm base lo) (.unitForm (ext lo) lo) (.var (A := .unitType) (i := 0) (ext lo) rfl)⟩
private def pair : Trace := .premise ⟨.hasType Γ p S, fun lo _ _ =>
  .sigmaPair (.unitForm base lo) (.unitForm (ext lo) lo) (.unitIntro base lo) (.unitIntro base lo)⟩

private def funTrace := node (.transport f F (redex F) k) [fn, equality F (.inl rfl)]
private def pairTrace := node (.transport p S (redex S) k) [pair, equality S (.inr rfl)]

private def replay (l : UniverseLimits) (t T : Expr) (trace : Trace) :=
  (verifyTransport checker l [] (.hasType Γ t T) trace).isSome

example : replay L f (redex F) funTrace = true := rfl
example : replay L p (redex S) pairTrace = true := rfl
example : replay L f F (node (.transport f (redex F) F k)
    [funTrace, node (.typeSymm F (redex F) k) [equality F (.inl rfl)]]) = true := rfl
example : replay L p S (node (.transport p (redex S) S k)
    [pairTrace, node (.typeSymm S (redex S) k) [equality S (.inr rfl)]]) = true := rfl
example : replay L f (redex S) (node (.transport f F (redex S) k)
    [fn, equality F (.inl rfl)]) = false := rfl
example : replay L f (redex F) (node (.transport f F (redex F) k) [fn]) = false := rfl
example : replay L p (redex F) funTrace = false := rfl
example : replay { L with height := 1 } f (redex F) funTrace = false := rfl
example : (verifyConversion checker L [] (.hasType Γ f (redex F)) funTrace).isSome = false := rfl

private def R := Expr.restrict .unitType .top .unit
private def forgetLeaf : Leaf := ⟨.subType Γ R .unitType (.lam R (.var 0)), fun lo _ _ =>
  .restrictForget (.restrictForm (.unitForm base lo) (.unitIntro (base.assumeFace rfl) lo))⟩
private def sectionLeaf : Leaf := ⟨.hasType Γ .unit R, fun lo _ _ =>
  .restrictSelf (.unitForm base lo) (.unitIntro base lo) rfl⟩

example : (checker.check L [] forgetLeaf.goal forgetLeaf).isSome = true := rfl
example : (checker.check L [] sectionLeaf.goal sectionLeaf).isSome = true := rfl
example : replay L .unit .unitType (node (.transport .unit R .unitType .zero)
    [.premise sectionLeaf, .premise forgetLeaf]) = false := rfl

example : Expr.transportTarget (.univ .zero) = false := rfl
example : Expr.transportTarget (.var 0) = false := rfl

-- The argument in the conversion itself changes under substitution.
private def Δ := Γ.withTerm .unitType
private def openTarget := Expr.app (.lam .unitType F) (.var 0)
private theorem lo : L.Allows .zero := ⟨trivial, by decide⟩
private theorem lk : L.Allows k := ⟨⟨trivial, trivial⟩, by decide⟩
private theorem openTransport : Derivable L (.hasType Δ f openTarget) := by
  have g : CheckedContext L Δ := ext lo
  have u := Derivable.unitForm g lo
  have g' : CheckedContext L (Δ.withTerm .unitType) := .extendContext g u rfl
  have arg : Derivable L (.hasType Δ (.var 0) .unitType) := .var (A := .unitType) g rfl
  have cod := Derivable.univForm (l := k) g' ⟨lk.1, by decide⟩
  have body := (formed lo lk g' F (.inl rfl)).memberOfType
  have ft := formed lo lk g F (.inl rfl)
  have app : Derivable L (.hasType Δ openTarget (.univ k)) := .piApp (.piLam u cod body) arg
  have e : Derivable L (.termEq Δ openTarget F (.univ k)) :=
    .termEqStep app ft.memberOfType (.piBeta u cod body arg rfl)
  have typing : Derivable L (.hasType Δ f F) :=
    .piLam u (.unitForm g' lo) (.var (i := 0) (A := .unitType) g' rfl)
  exact .transport typing (.typeSymm (.codeCongr (.typeOfMember app lk) ft e rfl rfl)) rfl

example : Derivable L (.hasType Γ f (redex F)) :=
  openTransport.substTerm (CheckedTermSubst.single (Derivable.unitIntro base lo) rfl)

example : Derivable L (.hasType (Δ.withFace (.eq (.var 0) .zero)) f openTarget) :=
  openTransport.assumeFace (φ := .eq (.var 0) .zero) rfl

example : Derivable L (.hasType (Δ.substCube (Ξ' := []) (.single CubeTyping.zero)) f openTarget) :=
  openTransport.substCube (Ξ' := []) (.single CubeTyping.zero)

-- A genuine typing and reflexive invariant comparison do not bypass
-- the target restriction, even for a well-formed universe.
private def code : Trace := .premise ⟨.hasType Γ .unitType (.univ k), fun a b _ =>
  .memberOfType (.typeLift (.unitForm base a) b (by exact Nat.zero_le _))⟩
private def universeEq := node (.typeRefl (.univ k) (.succ k))
  [.premise ⟨.isType Γ (.univ k) (.succ k), fun _ _ hi => .univForm base hi⟩]

example : (verifyConversion checker L [] (.typeEq Γ (.univ k) (.univ k) (.succ k))
    universeEq).isSome = true := rfl
example : replay L .unitType (.univ k) (node (.transport .unitType (.univ k) (.univ k) (.succ k))
    [code, universeEq]) = false := rfl

#print axioms openTransport
#print axioms verifyTransport_sound
#print axioms Derivable.no_univ_self
#print axioms Semantics.Initial.Evaluation.fundamental
#print axioms Semantics.Initial.Presentation.sound

end TransportTests
