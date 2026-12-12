import RzkCore.FullVerify
import Semantics.CoreSoundness

open RzkCore RzkCore.FullVerify

namespace ProjectionTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker L).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def conv (r : ConversionRule) (cs : List Proof) := core (.conversion r) cs
private def base := core .base
private def U (c : Proof) := Proof.node .unitType [c]
private def u (c : Proof) := Proof.node .unit [c]
private def T := Expr.unitType
private def t := Expr.unit
private def x := Expr.var 0
private def B (y : Expr) := Expr.id T y t
private def S := Expr.sigma T (B x)
private def F := Expr.pi T S
private def extend (c : Proof) := core (.extend T .zero) [c, U c]
private def formed (c : Proof) :=
  let d := extend c
  core (.id T x t .zero) [U d, core (.var 0 T) [d], u d]

private def sumType (c : Proof) :=
  core (.sigma T (B x) .zero .zero .zero) [U c, formed c]
private def withFunc (c : Proof) :=
  core (.extend F .zero) [c, core (.pi T S .zero .zero .zero) [U c, sumType (extend c)]]

-- f g : Unit → Σ (a : Unit), Id Unit a unit, x : Unit.
-- All projections below are neutral.
private def Γ := ((Context.withTerm ⟨[], [], []⟩ F).withTerm F).withTerm T
private def ctx := extend (withFunc (withFunc base))
private def f := Expr.var 1
private def g := Expr.var 2
private def p := Expr.app f x
private def q := Expr.app f t
private def r := Expr.app g t
private def pairs := conv (.appCongrAt T S f f x t .zero)
  [conv (.termRefl f F) [core (.var 1 F) [ctx]],
   conv (.unitEta x) [core (.var 0 T) [ctx]], conv (.typeRefl S .zero) [sumType ctx]]
private def first (h : Proof) := conv (.fstCongr T (B x) p q) [h]
private def fibers (h : Proof) :=
  conv (.familyCongr T (B x) (.fst q) (.fst p) .zero .zero)
    [U ctx, formed ctx, conv (.termSymm (.fst p) (.fst q) T) [first h]]
private def rule := ConversionRule.sndCongr T (B x) p q .zero
private def second (h : Proof) := conv rule [h, fibers h]
private def goal := Judgment.termEq Γ (.snd p) (.snd q) (B (.fst p))
#guard check (.termEq Γ (.fst p) (.fst q) T) (first pairs)
#guard check goal (second pairs)
#guard !check (.termEq Γ (.fst p) (.fst r) T) (conv (.fstCongr T (B x) p r) [pairs])
-- Even with valid fiber equality from Unit η, pairs for p and q cannot
-- witness equality of p and r.
private def etaFirst (i : Nat) (a : Expr) (ha : Proof) :=
  let z := Expr.app (.var i) a
  conv (.unitEta (.fst z)) [core (.fst T (B x) z)
    [core (.app T S (.var i) a) [core (.var i F) [ctx], ha]]]
private def rp := conv (.termTrans (.fst r) t (.fst p) T)
  [etaFirst 2 t (u ctx), conv (.termSymm (.fst p) t T)
    [etaFirst 1 x (core (.var 0 T) [ctx])]]
private def rpFibers := conv (.familyCongr T (B x) (.fst r) (.fst p) .zero .zero)
  [U ctx, formed ctx, rp]
#guard check (.typeEq Γ (B (.fst r)) (B (.fst p)) .zero) rpFibers
#guard !check (.termEq Γ (.snd p) (.snd r) (B (.fst p)))
  (conv (.sndCongr T (B x) p r .zero) [pairs, rpFibers])
#guard !check (.termEq Γ (.snd p) (.snd q) (B (.fst q))) (second pairs)
#guard !check goal (conv rule [pairs])
#guard !check goal (conv rule [pairs, fibers pairs, pairs])
#guard !check goal (conv rule [pairs, conv (.familyCongr T (B x) (.fst p) (.fst q) .zero .zero)
  [U ctx, formed ctx, first pairs]])
#guard !check goal (conv (.sndCongr T (B x) p q (.succ .zero)) [pairs, fibers pairs])
#guard !check goal (first pairs)
#guard (ConversionRule.sndCongr T (.var 1) p q .zero |>.plan L Γ).isSome
#guard (ConversionRule.sndCongr (.univ .zero) x p q .zero |>.plan L Γ).isNone

private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨⟨"local", "sha", "module", [], n⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def eqP := decl "pairs" (.termEq Γ p q S)
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩
private def compare := submit (decl "comparison" goal) (second (ref eqP))
#guard (run [] [submit eqP pairs, compare]).map (fun ds =>
    ds.map fun d => (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations)) =
    some [([], [useOf eqP, useOf eqP]), ([], [])]
#guard (run [] [compare, submit eqP pairs]).isNone

#print axioms Derivable.termEqTyped
#print axioms Derivable.substTerm
#print axioms Derivable.reindexCube
#print axioms ConversionRule.plan
#print axioms closed_sound
#print axioms Semantics.Initial.Evaluation.fundamental
#print axioms Semantics.Initial.Presentation.sound

end ProjectionTests
