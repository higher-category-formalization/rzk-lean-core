import RzkCore.OrderedReplay
import RzkCore.TopeFamily
import Semantics.Examples.HorizontalInterval

open RzkCore RzkCore.FullVerify RzkCore.FullVerify.TopeFamily

namespace TopeFamilyTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def base := core .base
private def hT := Proof.node .unitType [base]
private def lo := Tope.eq (.var 0) .zero
private def hi := Tope.eq (.var 0) .one
private def edge := Tope.disj lo hi
private def narrow : Family := ⟨.interval, lo, .top⟩

-- Family bounds are covariant, unlike the domains of ordinary shape functions.
#guard narrow.check [] .top .topIntro
#guard narrow.check [] edge (.disjIntroL (.assume 0))
#guard !narrow.check [] hi (.assume 0)
#guard !({narrow with bound := .top, body := lo}).check [] lo (.assume 0)
#guard !({narrow with body := .eq (.var 1) .one}).check [] .top .topIntro
#guard !({narrow with bound := .eq (.var 1) .one}).check [] .top .topIntro
#guard !narrow.check [] (.eq (.var 1) (.var 1)) .eqRefl
#guard !({narrow with cube := .unit}).check [] .top .topIntro

private theorem first : narrow.Valid [] edge :=
  Family.check_sound (c := .disjIntroL (.assume 0)) rfl
private theorem second : (narrow.widen edge).Valid [] .top :=
  Family.check_sound (c := .topIntro) rfl
example : narrow.Valid [] .top := first.trans second
example : ((narrow.widen edge).widen .top).effective =
    .conj .top (.conj edge (.conj lo .top)) := rfl

-- The bound and the certificate mention an *older* coordinate.
private def original : Family := ⟨.interval, .eq (.var 1) (.var 0), .top⟩
private def larger := Tope.disj (.eq (.var 1) (.var 0)) hi
private def viaOld := TopeCert.disjIntroL (.eqTrans (.var 1) .eqRefl (.assume 0))
private theorem checked : original.check [.interval] larger viaOld := rfl
example : ({narrow with bound := .eq .zero (.var 0)}).check []
    (.disj (.eq .zero (.var 0)) hi) (.disjIntroL (.eqTrans .zero .eqRefl (.assume 0))) :=
  Family.check_subst (CubeSubst.single CubeTyping.zero) checked
example : ({narrow with bound := .eq (.var 2) (.var 0)}).check [.unit, .interval]
    (.disj (.eq (.var 2) (.var 0)) hi) (.disjIntroL (.eqTrans (.var 2) .eqRefl (.assume 0))) :=
  Family.check_subst (CubeSubst.weaken .unit _) checked

-- A neutral section over this family returns Unit restricted at the point.
private def fiber (i : CubeTerm) := Expr.restrict .unitType (.eq i .zero) .unit
private def sectionAt (f : Family) (ψ : Tope) (cert : TopeCert)
    (Ξ : CubeCtx) (Φ : TopeCtx) (evidence : TopeCert) : Application :=
  let guard := (f.widen ψ).effective
  let B := fiber (.var 0)
  let F := Expr.shapePi f.cube guard B
  let hB := core (.restrict .unitType lo .unit .zero) [hT, .node .unit [base]]
  let ext := core (.extend F .zero) [base, core (.shapePi f.cube guard B .zero) [base, hB]]
  ⟨⟨Ξ, Φ, [(.id, F)]⟩, f, ψ, cert, .var 0, B, core (.var 0 F) [ext],
    .zero, evidence, fiber .zero⟩

def endpoint := sectionAt narrow .top .topIntro [] [] (.conjIntro .topIntro (.conjIntro .eqRefl .topIntro))

#guard endpoint.verify L
example : Derivable L (.hasType endpoint.ctx (.shapeApp (.var 0) .zero) (fiber .zero)) :=
  (Application.verify_sound (a := endpoint) (L := L) rfl).typed
#guard !({endpoint with result := fiber .one}).verify L
#guard !({endpoint with arg := .one, result := fiber .one}).verify L
#guard !({endpoint with arg := .star}).verify L
#guard !({endpoint with evidence := .conjIntro .topIntro .topIntro}).verify L
#guard !({endpoint with proof := base}).verify L
#guard !({endpoint with fn := .var 1}).verify L

-- Keep both the original bound and the concrete body.
private def byBody (φ : Tope) := sectionAt ⟨.interval, .top, φ⟩ .top .topIntro [] []
  (.conjIntro .topIntro (.conjIntro .topIntro .eqRefl))
#guard (byBody lo).verify L
#guard !(byBody hi).verify L

-- Even when all the other checks pass, S-TopeFam cannot borrow Φ.
private def ambient := sectionAt ⟨.interval, .top, .top⟩ (.eq (.var 1) .zero) (.assume 1)
  [.interval] [lo] (.conjIntro (.assume 0) (.conjIntro .topIntro .topIntro))
private def useOnly (a : Application) :=
  (checker L).verify (.hasType a.ctx (.shapeApp a.fn a.arg) a.result)
    (core (.shapeApp a.family.cube a.guard a.fiber a.fn a.arg a.evidence) [a.proof])
#guard useOnly ambient
#guard verifyTopeCert [.interval, .interval] [.top, .eq (.var 1) .zero] ambient.inclusion ambient.target
#guard !ambient.verify L

-- With A arbitrary, λ t → recBOT inhabits the function on the clipped
-- family. Only application at the point fails in the unrestricted context.
def empty : Application :=
  let f : Family := ⟨.interval, .bot, .top⟩
  let guard := (f.widen .top).effective
  let U := Expr.univ .zero
  let A := Expr.var 0
  let ctx := core (.extend U (.succ .zero)) [base, core (.universe .zero) [base]]
  let hA := core (.decode A .zero) [core (.var 0 U) [ctx]]
  let bottom := TopeCert.conjElimL .top (.conjElimR .top (.assume 0))
  let fn := core (.shapeLam .interval guard A .recBot .zero)
    [ctx, hA, .node (.recBot A .zero bottom) [hA]]
  ⟨⟨[], [], [(.id, U)]⟩, f, .top, .topIntro, .shapeLam .interval guard .recBot, A, fn,
    .zero, .conjIntro .topIntro (.conjIntro (.assume 0) .topIntro), A⟩

#guard empty.family.check [] empty.target empty.inclusion
#guard (checker L).verify (.hasType empty.ctx empty.fn empty.functionType) empty.proof
#guard !empty.verify L
#guard ({empty with ctx := empty.ctx.withFace .bot}).verify L
#guard !({empty with ctx := empty.ctx.withFace .top}).verify L

open Semantics Semantics.ShapeContexts

private theorem consistent (h : TopeEntails [] [] .bot) : False := by
  let point : Points (horizontalInterval.diagram.obj 0 0) [] := ⟨fun _ => .star, fun _ => .star⟩
  exact entails_sound horizontalInterval h point (by simp [satisfies])

-- Even a body that entails the target does not allow narrowing the bound.
example (cert : TopeCert) :
    ({narrow with bound := .top, body := lo}).check [] lo cert = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have incl : TopeEntails [.interval] [.top] lo := (Family.check_sound accepted).inclusion
  have bad : TopeEntails [] [.top] (.eq .one .zero) :=
    incl.subst (CubeSubst.single CubeTyping.one)
  apply consistent
  exact (.zeroNeOne (.eqSymm (bad.refine (by simp [TopeEntails.topIntro]))))

-- No change to the certificate can enable this application.
example (limits : UniverseLimits) (cert : TopeCert) :
    ({empty with evidence := cert}).verify limits = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have bad : TopeEntails [] [] .bot := (Application.verify_sound accepted).retained
  exact consistent bad

#print axioms Family.check_subst
#print axioms Family.Valid.trans
#print axioms Family.Valid.guard_iff
#print axioms Application.verify_sound
#print axioms Application.Valid.typed
#print axioms Application.Valid.retained

private def program (a : Application) : List (Ordered.Command L) :=
  [.topeFamily endpoint, .topeFamily a, .topeFamily endpoint]

#guard (Ordered.run [] (program endpoint)).toOption.map
  (fun (_, rs) => Ordered.lookups (program endpoint) rs) = some []
#guard (match Ordered.run [] (program empty) with
  | .error .topeFamily => true
  | _ => false)
#guard (match Ordered.run [] (program ambient) with
  | .error .topeFamily => true
  | _ => false)

example {cs : List (Ordered.Command L)} {ds rs} {a : Application}
    (ok : Ordered.run [] cs = .ok (ds, rs)) (mem : Ordered.Command.topeFamily a ∈ cs) :
    Derivable L (.hasType a.ctx (.shapeApp a.fn a.arg) a.result) :=
  (Ordered.run_sound ok).topeTerms a mem

#print axioms Ordered.CheckedAt.topeFamilies
#print axioms Ordered.Sound.topeTerms
#print axioms Ordered.run_sound

end TopeFamilyTests
