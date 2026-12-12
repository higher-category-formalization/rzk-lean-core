import RzkCore.FullVerify
import Semantics.CoreSoundness

open RzkCore RzkCore.FullVerify

namespace SigmaEtaTests

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker limits).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def conv (r : ConversionRule) (cs : List Proof) := core (.conversion r) cs
private def one := Level.succ .zero
private def U := Expr.univ .zero
private def X := Expr.var 0
private def S := Expr.sigma U X
private def domain (c : Proof) := core (.universe .zero) [c]
private def family (c : Proof) :=
  let under := core (.extend U one) [c, domain c]
  core (.decode X .zero) [core (.var 0 U) [under]]
private def extend (c : Proof) :=
  core (.extend S one) [c, core (.sigma U X one .zero one) [domain c, family c]]

-- Two neutral pairs q, p : Σ (X : U₀), X.
private def Γ := (Context.withTerm ⟨[], [], []⟩ S).withTerm S
private def ctx := extend (extend (core .base))
private def p := Expr.var 0
private def q := Expr.var 1
private def hp := core (.var 0 S) [ctx]
private def hq := core (.var 1 S) [ctx]
private def pack (z : Expr) := Expr.pair (.fst z) (.snd z)
private def rebuild (z : Expr) (h : Proof) :=
  core (.pair U X (.fst z) (.snd z) one .zero)
    [domain ctx, family ctx, core (.fst U X z) [h], core (.snd U X z) [h]]
#guard check (.hasType Γ (pack p) S) (rebuild p hp)
#guard check (.hasType Γ (pack q) S) (rebuild q hq)

-- Each second projection inhabits the type selected by its own first projection.
private def mixed := Expr.pair (.fst p) (.snd q)
private def sq := core (.snd U X q) [hq]
#guard check (.hasType Γ (.snd q) (.fst q)) sq
#guard !check (.hasType Γ (.snd q) (.fst p)) sq
#guard !check (.hasType Γ mixed S)
  (core (.pair U X (.fst p) (.snd q) one .zero)
    [domain ctx, family ctx, core (.fst U X p) [hp], sq])

private def goal := Judgment.termEq Γ (pack p) p S
private def rule := ConversionRule.sigmaEta U X p one .zero
private def premises := [domain ctx, family ctx, hp]
private def eta := conv rule premises
#guard check goal eta
#guard check (.termEq Γ (pack q) q S)
  (conv (.sigmaEta U X q one .zero) [domain ctx, family ctx, hq])
#guard !check (.termEq Γ mixed p S) eta
#guard !check (.termEq Γ (pack p) q S) eta
#guard !check (.termEq Γ (pack p) p (.sigma U U)) eta
#guard !check goal (conv rule [domain ctx, family ctx, hq])
#guard !check goal (conv rule [family ctx, domain ctx, hp])
#guard !check goal (conv rule [domain ctx, hp])
#guard !check goal (conv rule (premises ++ [hp]))

-- A well-formed family under the same binder can still be the wrong fiber.
private def otherFamily := Proof.node .unitType [core (.extend U one) [ctx, domain ctx]]
#guard check (.isType (Γ.withTerm U) .unitType .zero) otherFamily
#guard !check goal (conv rule [domain ctx, otherFamily, hp])

-- Keep both annotations in bounds and check the actual classifiers of the premises.
#guard !check goal (conv (.sigmaEta U X p .zero .zero) premises)
#guard !check goal (conv (.sigmaEta U X p one one) premises)
private def raised := core (.raiseType X .zero one) [family ctx]
#guard check goal (conv (.sigmaEta U X p one one) [domain ctx, raised, hp])
#guard !(checker ⟨0, fun _ => 0, 1⟩).verify goal eta
#guard !check goal (conv (.sigmaEta U X p (.succ one) .zero) premises)
#guard !check goal (conv (.sigmaEta U X p one (.succ one)) premises)

-- Constant fibers isolate the conversion check. This mixed pair is
-- well typed, unlike the previous one, but is not the η expansion of p.
private def C := Expr.sigma U U
private def constExtend (c : Proof) :=
  let under := core (.extend U one) [c, domain c]
  core (.extend C one) [c, core (.sigma U U one one one) [domain c, domain under]]
private def Δ := (Context.withTerm ⟨[], [], []⟩ C).withTerm C
private def cc := constExtend (constExtend (core .base))
private def cp := core (.var 0 C) [cc]
private def cq := core (.var 1 C) [cc]
private def codomain := domain (core (.extend U one) [cc, domain cc])
private def ceta := conv (.sigmaEta U U p one one) [domain cc, codomain, cp]
#guard check (.hasType Δ mixed C)
  (core (.pair U U (.fst p) (.snd q) one one)
    [domain cc, codomain, core (.fst U U p) [cp], core (.snd U U q) [cq]])
#guard check (.termEq Δ (pack p) p C) ceta
#guard !check (.termEq Δ mixed p C) ceta

private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨⟨"local", "sha", "module", [], n⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (h : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨h, []⟩⟩
private def dom := decl "domain" (.isType Γ U one)
private def cod := decl "family" (.isType (Γ.withTerm U) X .zero)
private def arg := decl "pair" (.hasType Γ p S)
private def shared := conv rule [ref dom, ref cod, ref arg]
private def roundTrip := conv (.termTrans (pack p) p (pack p) S)
  [shared, conv (.termSymm (pack p) p S) [shared]]
private def result := submit (decl "roundTrip" (.termEq Γ (pack p) (pack p) S)) roundTrip
private def history := [submit dom (domain ctx), submit cod (family ctx)]
private def uses := [useOf dom, useOf cod, useOf arg]
#guard (run [] (history ++ [submit arg hp, result])).map (fun ds => ds.head?.map (fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations))) =
  some (some ([], uses ++ uses))
#guard (run [] (history ++ [result, submit arg hp])).isNone

#print axioms Derivable.sigmaEta
#print axioms Derivable.termEqTyped
#print axioms Derivable.substTerm
#print axioms Derivable.reindexCube
#print axioms ConversionRule.plan
#print axioms closed_sound
#print axioms Semantics.Initial.Evaluation.fundamental
#print axioms Semantics.Initial.Presentation.sound

end SigmaEtaTests
