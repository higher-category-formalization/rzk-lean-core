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

-- A type bundled with an element. The target of the second comparison
-- is now itself a projection, and the first projection really changes.
private def l1 := Level.succ .zero
private def un := Expr.univ .zero
private def su := Expr.sigma un x
private def fu := Expr.pi T su
private def tyU (c : Proof) := core (.universe .zero) [c]
private def suType (c : Proof) :=
  let under := core (.extend un l1) [c, tyU c]
  core (.sigma un x l1 .zero l1)
    [tyU c, core (.decode x .zero) [core (.var 0 un) [under]]]
private def fuType := core (.pi T su .zero l1 l1) [U base, suType (extend base)]
private def ctxU := extend (core (.extend fu l1) [base, fuType])
private def gammaU := (Context.withTerm ⟨[], [], []⟩ fu).withTerm T
private def psU := conv (.appCongrAt T su f f x t l1)
  [conv (.termRefl f fu) [core (.var 1 fu) [ctxU]],
   conv (.unitEta x) [core (.var 0 T) [ctxU]], conv (.typeRefl su l1) [suType ctxU]]
private def firstU := conv (.fstCongr un x p q) [psU]
private def firstUSym := conv (.termSymm (.fst p) (.fst q) un) [firstU]
private def fiberU := conv (.familyCongr un x (.fst q) (.fst p) l1 .zero)
  [tyU ctxU, core (.decode x .zero) [core (.var 0 un) [core (.extend un l1) [ctxU, tyU ctxU]]],
   firstUSym]
#guard check (.termEq gammaU p q su) psU
#guard check (.typeEq gammaU (.fst q) (.fst p) .zero) fiberU
#guard check (.termEq gammaU (.snd p) (.snd q) (.fst p))
  (conv (.sndCongr un x p q .zero) [psU, fiberU])
private def pU := core (.app T su f x) [core (.var 1 fu) [ctxU], core (.var 0 T) [ctxU]]
private def pUrefl := conv (.termRefl p su) [pU]
private def pUfibre := core (.decode (.fst p) .zero) [core (.fst un x p) [pU]]
#guard check (.termEq gammaU (.snd p) (.snd p) (.fst p))
  (conv (.sndCongr un x p p .zero) [pUrefl, conv (.typeRefl (.fst p) .zero) [pUfibre]])

private def qU := core (.app T su f t) [core (.var 1 fu) [ctxU], u ctxU]
private def rebuild (z : Expr) (h : Proof) :=
  core (.pair un x (.fst z) (.snd z) l1 .zero)
    [tyU ctxU, core (.decode x .zero) [core (.var 0 un) [core (.extend un l1) [ctxU, tyU ctxU]]],
     core (.fst un x z) [h], core (.snd un x z) [h]]
private def pack (z : Expr) := Expr.pair (.fst z) (.snd z)
private def goalU := Judgment.termEq gammaU (pack p) (pack q) su
private def ruleU := ConversionRule.pairCongr un x (.fst p) (.fst q) (.snd p) (.snd q)
private def seconds := conv (.sndCongr un x p q .zero) [psU, fiberU]
private def left := rebuild p pU
private def right := rebuild q qU
#guard check goalU (conv ruleU [left, right, firstU, seconds])
-- The same elements also compare in the right fiber. That proof cannot
-- replace the comparison in the left fiber requested by pairCongr.
private def secondsRight :=
  conv (.termSymm (.snd q) (.snd p) (.fst q))
    [conv (.sndCongr un x q p .zero) [conv (.termSymm p q su) [psU],
      conv (.typeSymm (.fst q) (.fst p) .zero) [fiberU]]]
#guard check (.termEq gammaU (.snd p) (.snd q) (.fst q)) secondsRight
#guard !check goalU (conv ruleU [left, right, firstU, secondsRight])
#guard !check goalU (conv ruleU [left, left, firstU, seconds])
#guard !check goalU (conv ruleU [left, right, firstUSym, seconds])
#guard !check goalU (conv ruleU [left, right, firstU, firstU])
#guard !check goalU (conv ruleU [left, right, firstU])
#guard !check goalU (conv ruleU [left, right, firstU, seconds, firstU])
#guard !check (.termEq gammaU (pack p) q su) (conv ruleU [left, right, firstU, seconds])
#guard !check (.termEq gammaU (.snd p) (.snd q) (.fst q)) seconds
#guard !(checker ⟨0, fun _ => 0, 1⟩).verify goalU (conv ruleU [left, right, firstU, seconds])

private def pairU := decl "left" (.hasType gammaU (pack p) su)
private def pairV := decl "right" (.hasType gammaU (pack q) su)
private def eqFirst := decl "first" (.termEq gammaU (.fst p) (.fst q) un)
private def eqSecond := decl "second" (.termEq gammaU (.snd p) (.snd q) (.fst p))
private def bundle := submit (decl "bundle" goalU)
  (conv ruleU [ref pairU, ref pairV, ref eqFirst, ref eqSecond])
#guard (run [] [submit pairU left, submit pairV right, submit eqFirst firstU,
    submit eqSecond seconds, bundle]).map (fun ds => ds.head?.map (fun d =>
      (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations))) =
  some (some ([], [useOf pairU, useOf pairV, useOf eqFirst, useOf eqSecond]))
#guard (run [] [submit pairU left, submit pairV right, submit eqFirst firstU,
    bundle, submit eqSecond seconds]).isNone

-- A code obtained by second projection also supports transport.
private def closed : Context := ⟨[], [], []⟩
private def c := Expr.snd (.pair t T)
private def code := core (.encode T .zero) [U base]
private def typedPair := core (.pair T un t T .zero l1) [U base, tyU (extend base), u base, code]
private def codeEq := conv (.sigmaSndBeta T un t T) [typedPair, code]
private def intoCode := conv (.codeCongr T c .zero)
  [U base, core (.decode c .zero) [core (.snd T un (.pair t T)) [typedPair]],
   conv (.termSymm c T un) [codeEq]]
#guard check (.hasType closed t c) (conv (.transport t T c .zero) [u base, intoCode])
#guard !check (.hasType closed t c) (conv (.transport t T c .zero) [u base, codeEq])
#guard !(ConversionRule.transport t T un .zero |>.plan L closed).isSome
#guard !(ConversionRule.transport t T x .zero |>.plan L gammaU).isSome

#print axioms Derivable.univMember_bounds
#print axioms Derivable.termEqTyped
#print axioms Derivable.substTerm
#print axioms Derivable.reindexCube
#print axioms ConversionRule.plan
#print axioms closed_sound
#print axioms Semantics.Initial.Evaluation.fundamental
#print axioms Semantics.Initial.Presentation.sound

end ProjectionTests
