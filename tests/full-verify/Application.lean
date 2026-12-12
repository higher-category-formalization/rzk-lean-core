import RzkCore.FullVerify
import Semantics.CoreSoundness

open RzkCore RzkCore.FullVerify

namespace ApplicationTests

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
private def F := Expr.pi T (B x)
private def extend (c : Proof) := core (.extend T .zero) [c, U c]
private def formed (c : Proof) :=
  let d := extend c
  core (.id T x t .zero) [U d, core (.var 0 T) [d], u d]

-- A free f : (x : Unit) → Id Unit x unit and a free y : Unit.
-- The two applications are neutral and their fibers differ syntactically.
private def Γ := (Context.withTerm ⟨[], [], []⟩ F).withTerm T
private def ctx :=
  extend (core (.extend F .zero)
    [base, core (.pi T (B x) .zero .zero .zero) [U base, formed base]])
private def f := Expr.var 1
private def hf := core (.var 1 F) [ctx]
private def hx := core (.var 0 T) [ctx]
private def funcs := conv (.termRefl f F) [hf]
private def args := conv (.unitEta x) [hx]
private def back := conv (.termSymm x t T) [args]
private def fibers (p : Proof) :=
  conv (.familyCongr T (B x) t x .zero .zero)
    [U ctx, formed ctx, conv (.termSymm x t T) [p]]
private def rule := ConversionRule.appCongrAt T (B x) f f x t .zero
private def goal := Judgment.termEq Γ (.app f x) (.app f t) (B x)
private def proof := conv rule [funcs, args, fibers args]
#guard check goal proof
#guard !check (.termEq Γ (.app f x) (.app f t) (B t)) proof
#guard !check goal (conv rule [funcs, back, fibers args])
#guard !check goal (conv rule [funcs, args])
#guard !check goal (conv rule [funcs, args, fibers args, args])
#guard !check goal (conv rule [funcs, args,
  conv (.familyCongr T (B x) x t .zero .zero) [U ctx, formed ctx, args]])
#guard !check goal (conv (.appCongrAt T (B x) f f x t (.succ .zero))
  [funcs, args, fibers args])
#guard !check goal (conv (.appCongr T (B x) f f x) [funcs, hx])

-- Identical fibers also allow a variable head. A changed fiber cannot
-- silently transport into a bare variable or universe.
private def allowed (A C a b : Expr) :=
  (ConversionRule.appCongrAt A C f f a b .zero).plan L Γ
#guard (allowed T (.var 1) x t).isSome
#guard (allowed (.univ .zero) x x T).isNone
#guard (allowed (.univ (.succ .zero)) x (.univ .zero) T).isNone

private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨⟨"local", "sha", "module", [], n⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def eqF := decl "functions" (.termEq Γ f f F)
private def eqA := decl "arguments" (.termEq Γ x t T)
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩
private def compare := submit (decl "comparison" goal)
  (conv rule [ref eqF, ref eqA, fibers (ref eqA)])
#guard (run [] [submit eqF funcs, submit eqA args, compare]).map (fun ds =>
    ds.map fun d => (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations)) =
    some [([], [useOf eqF, useOf eqA, useOf eqA]), ([], []), ([], [])]
#guard (run [] [submit eqF funcs, compare, submit eqA args]).isNone

#print axioms Derivable.termEqTyped
#print axioms Derivable.substTerm
#print axioms Derivable.reindexCube
#print axioms ConversionRule.plan
#print axioms closed_sound
#print axioms Semantics.Initial.Evaluation.fundamental
#print axioms Semantics.Initial.Presentation.sound

end ApplicationTests
