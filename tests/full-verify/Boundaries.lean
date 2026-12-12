import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace BoundaryTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker L).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def conversion (r : ConversionRule) (cs : List Proof) := core (.conversion r) cs

-- Two unrestricted coordinates and two free terms a,b : A.
private def i := CubeTerm.var 0
private def left := Tope.eq i .zero
private def right := Tope.eq i .one
private def upper := Tope.eq (.var 1) .one
private def U := Expr.univ .zero
private def Γ : Context :=
  ⟨[.interval, .interval], [], [(.id, .var 1), (.id, .var 0), (.id, U)]⟩
private def A := Expr.var 2
private def a := Expr.var 1
private def b := Expr.var 0
private def form (c : Proof) (n : Nat) := core (.decode (.var n) .zero) [core (.var n U) [c]]
private def ctx :=
  let base := core .base
  let d := core (.extend U (.succ .zero)) [base, core (.universe .zero) [base]]
  let e := core (.extend (.var 0) .zero) [d, form d 0]
  core (.extend (.var 1) .zero) [e, form e 1]
private def hA := form ctx 2
private def ha := core (.var 1 (.var 0)) [ctx]
private def hb := core (.var 0 (.var 1)) [ctx]

private def idA := Expr.app (.lam A (.var 0)) a
private def ext := core (.extend A .zero) [ctx, hA]
private def arg := core (.var 0 A) [ext]
private def applied := core (.app A (.var 3) (.lam A (.var 0)) a)
  [core (.lam A (.var 3) (.var 0) .zero .zero) [hA, form ext 3, arg], ha]
private def beta := conversion (.piBeta A (.var 3) (.var 0) a .zero .zero) [hA, form ext 3, arg, ha]
private def agree := conversion (.termSymm idA a A) [beta]

private def faces (φ : Tope) (v : Expr) := Faces.more ⟨left, a⟩ (.last ⟨φ, v⟩)
private def boundary (φ : Tope) (v : Expr) := Expr.recOr left a φ v
private def R (φ : Tope) (v : Expr) := Expr.restrict A (.disj left φ) (boundary φ v)
private def admission := Admission.points
  [⟨[.zero, .zero], [.eqRefl]⟩, ⟨[.one, .one], [.eqRefl]⟩]
private def step (φ : Tope) (v : Expr) (act : BoundaryAction) (cs : List Proof) (extra := 0) :=
  Proof.node (.boundaries ⟨faces φ v, A, .zero, act⟩ extra) cs
private def premises := [hA, ha, agree, applied]
private def same := conversion (.termRefl a A) [ha]
private def sectionProof (φ : Tope) (second : Proof := agree) :=
  step φ idA (.introduce a admission) (ha :: same :: second :: premises)
private def compute (φ : Tope) (v : Expr) (cert : TopeCert) (extra := 1) :=
  step φ idA (.compute a ⟨φ, v⟩ cert) (sectionProof φ :: premises) extra
private def result (g : Context) (φ : Tope) (v : Expr) :=
  Judgment.termEq g (a.cast (R φ idA) A) v A

-- Formation and introduction require no ambient cover of the interval.
-- The section a agrees by reflexivity on the left and by β on the right.
#guard check (.isType Γ (R right idA) .zero) (step right idA .form premises)
#guard check (.hasType Γ a (R right idA)) (sectionProof right)
#guard check (.termEq (Γ.withFace right) a a A) same
#guard !check (.hasType Γ a (R right idA)) (sectionProof right same)
#guard !check (.hasType Γ a (R right idA)) (sectionProof right beta)

-- The extra face is active at computation time. Admission still needs
-- both endpoints at the original site, before this refinement.
#guard check (result (Γ.withFace right) right idA) (compute right idA (.assume 0))
#guard !check (result (Γ.withFace right) right idA) (compute right idA (.assume 0) 0)
#guard check (result (Γ.withFace (.eq .one i)) right idA) (compute right idA (.eqSymm (.assume 0)))
#guard !check (result (Γ.withFace (.eq .one i)) right idA) (compute right idA (.assume 0))
#guard !check (result Γ right idA) (compute right idA (.assume 0) 0)
#guard !check (result (Γ.withFace left) right idA) (compute right idA (.assume 0))
#guard !check (result (Γ.withFace right) right a) (compute right a (.assume 0))

-- Arbitrary a and b can be prescribed at disjoint endpoints. The
-- empty intersection does not supply an equation on the right alone.
private def empty := TopeCert.zeroNeOne (.eqTrans i (.eqSymm (.assume 1)) (.assume 0))
private def vacuous := conversion (.equalityOnEmpty A a b empty) [ha, hb]
private def different := [hA, ha, vacuous, hb]
#guard check (.isType Γ (R right b) .zero) (step right b .form different)
#guard !check (.hasType Γ a (R right b))
  (step right b (.introduce a admission) (ha :: same :: vacuous :: different))

-- Formation and computation allow an empty sibling at the actual
-- site (extra = 0). Extend the context by a section with distinct
-- prescribed values and compute its right endpoint.
private def atOne := Γ.withFace right
private def formed := step right b .form different
#guard check (.isType atOne (R right b) .zero) formed
private def withSection := atOne.withTerm (R right b)
private def hc := core (.extend (R right b) .zero) [ctx, formed]
private def s := Expr.var 0
private def hs := core (.var 0 (R right b)) [hc]
private def a' := Expr.var 2
private def b' := Expr.var 1
private def A' := Expr.var 3
private def ha' := core (.var 2 (.var 0)) [hc]
private def hb' := core (.var 1 (.var 1)) [hc]
private def fs := Faces.more ⟨left, a'⟩ (.last ⟨right, b'⟩)
private def shifted := Expr.restrict A' (.disj left right) (.recOr left a' right b')
private def atEndpoint (φ : Tope) (v : Expr) :=
  Proof.node (.boundaries ⟨fs, A', .zero, .compute s ⟨φ, v⟩ (.assume 0)⟩ 0)
    [hs, form hc 3, ha', conversion (.equalityOnEmpty A' a' b' empty) [ha', hb'], hb']
#guard check (.termEq withSection (s.cast shifted A') b' A') (atEndpoint right b')
#guard !check (.termEq withSection (s.cast shifted A') a' A') (atEndpoint left a')

-- Even reflexive equations cannot justify introducing a fresh section
-- when one prescription is disjoint. The same introduction works in Γ.
private def alreadyRight := Admission.points
  [⟨[.zero, .zero], [.eqRefl, .eqRefl]⟩, ⟨[.one, .one], [.eqRefl, .eqRefl]⟩]
#guard check (.isType atOne (R right idA) .zero) (step right idA .form premises)
#guard !check (.hasType atOne a (R right idA))
  (step right idA (.introduce a alreadyRight) (ha :: same :: agree :: premises))

-- Moving the second prescription to j = 1 keeps both witnesses live
-- but creates a genuine corner at (0,1). Emptiness now fails there.
#guard (Admission.check Γ [left, upper] admission).isSome
#guard check (.termEq ((Γ.withFace left).withFace right) a b A) vacuous
#guard !check (.termEq ((Γ.withFace left).withFace upper) a b A) vacuous
#guard !check (.isType Γ (R upper b) .zero) (step upper b .form different)
#guard check (.isType Γ (R upper idA) .zero) (step upper idA .form premises)
#guard check (.hasType Γ a (R upper idA)) (sectionProof upper)
#guard check (result (Γ.withFace upper) upper idA) (compute upper idA (.assume 0))

private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨⟨"test", "pinned", "module", [], n⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩
-- The same terms are compared for the second boundary
-- and for the corner. Each named proof needs the exact local context.
private def law := decl "right" (.termEq (Γ.withFace right) a idA A)
private def corner := decl "corner" (.termEq ((Γ.withFace left).withFace right) a idA A)
private def sectionDecl := decl "section" (.hasType Γ a (R right idA))
private def atRight := decl "compute" (result (Γ.withFace right) right idA)
private def inputs := [hA, ha, ref corner, applied]
private def history (d : DeclarationInstance) := [
  submit law agree, submit corner agree,
  submit sectionDecl (step right idA (.introduce a admission) (ha :: same :: ref d :: inputs)),
  submit atRight (step right idA (.compute a ⟨right, idA⟩ (.assume 0))
    (ref sectionDecl :: inputs) 1)]
#guard (run [] (history law)).map (fun ds => ds.map (fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations))) =
  some [([], [useOf sectionDecl, useOf corner]), ([], [useOf law, useOf corner]),
    ([], []), ([], [])]
#guard (run [] (history corner)).isNone

namespace Restricted

-- A source guard must meet the ambient site. Only a branch crossed
-- with a prescription may be pruned, using their precise intersection.
private def site := Γ.withFace (.disj left right)
private def points := Admission.points [
  ⟨[.zero, .zero], [.eqRefl, .disjIntroL .eqRefl]⟩,
  ⟨[.one, .zero], [.eqRefl, .disjIntroR .eqRefl]⟩]
private def keepLeft := FaceCell.keep (.points [
  ⟨[.zero, .zero], [.eqRefl, .eqRefl, .disjIntroL .eqRefl]⟩])
private def keepRight := FaceCell.keep (.points [
  ⟨[.one, .zero], [.eqRefl, .eqRefl, .disjIntroR .eqRefl]⟩])
private def dropRight := FaceCell.prune empty
private def dropLeft := FaceCell.prune (.zeroNeOne (.eqTrans i (.eqSymm (.assume 0)) (.assume 1)))
private def rows := [[keepLeft, dropRight], [dropLeft, keepRight]]
private def arms := faces right b
private def request : RestrictedCase := ⟨arms, arms, A, .zero, .assume 0, points, rows⟩
private def sectionGoal := Judgment.hasType site (boundary right b) (R right b)
private def sameB := conversion (.termRefl b A) [hb]
private def inputs := [hA, ha, vacuous, hb, ha, vacuous, hb]
private def proof (r : RestrictedCase) (cs := [same, sameB]) :=
  Proof.node (.restrictedCase r) (inputs ++ cs)

#guard check sectionGoal (proof request)
#guard !check sectionGoal (proof request [same])
#guard !check sectionGoal (proof request [same, same])
#guard !check sectionGoal (proof request [sameB, same])
#guard !check sectionGoal (proof {request with cells := [[keepLeft, dropRight], []]})
#guard !check sectionGoal (proof {request with cells := rows ++ [[]]})
#guard !check sectionGoal (proof {request with cells := [[keepLeft, dropLeft], [dropLeft, keepRight]]})
#guard !check sectionGoal (proof {request with cells := [[keepLeft, dropRight], [dropLeft, dropRight]]}
  [same])
#guard !check sectionGoal (proof {request with cells := [[keepLeft, dropRight], [dropLeft, keepLeft]]})
#guard !check sectionGoal (proof {request with coverage := .disjIntroL (.assume 0)})
#guard !check sectionGoal (proof {request with admission := .points []})

-- The branch and boundary lists can be different lengths. There is
-- no ambient cover obligation for a singleton boundary at the left.
private def single := Faces.last ⟨left, a⟩
private def one := {request with boundary := single, cells := [[keepLeft], [dropLeft]]}
private def oneGoal := Judgment.hasType site (boundary right b) (.restrict A left a)
#guard check oneGoal (.node (.restrictedCase one) [hA, ha, vacuous, hb, ha, same])
#guard !check oneGoal (.node (.restrictedCase {one with cells := [[dropRight], [dropLeft]]})
  [hA, ha, vacuous, hb, ha])

-- At the left endpoint an entire boundary row may be vacuous.
-- The original prescription is still present in the conclusion.
private def off := Faces.last ⟨right, b⟩
private def here := Γ.withFace left
private def localOnly : RestrictedCase :=
  ⟨single, off, A, .zero, .assume 0, .points [⟨[.zero, .zero], [.eqRefl, .eqRefl]⟩], [[dropRight]]⟩
private def localGoal := Judgment.hasType here a (.restrict A right b)
#guard check localGoal (.node (.restrictedCase localOnly) [hA, ha, hb])
#guard !check localGoal (.node (.restrictedCase {localOnly with cells := [[]]}) [hA, ha, hb])
#guard !check localGoal (.node (.restrictedCase {localOnly with cells := [[dropLeft]]}) [hA, ha, hb])

-- A syntactically identical value computes using just the union.
-- Even a beta-equivalent second arm fails this particular shortcut.
private def common (v : Expr) (hv eq : Proof) :=
  let q : CommonCase := ⟨faces right v, A, .zero, a, .assume 0, points⟩
  Proof.node (.commonCase q) [hA, ha, ha, eq, hv]
#guard check (.termEq site (boundary right a) a A) (common a ha same)
#guard check (.hasType site (boundary right idA) A)
  (.node (.facePairs ⟨faces right idA, A, .zero, .assume 0, none⟩ points 0) premises)
#guard !check (.termEq site (boundary right idA) a A) (common idA applied agree)

private def leftLaw := decl "left-cell" (.termEq ((site.withFace left).withFace left) a a A)
private def rightLaw := decl "right-cell" (.termEq ((site.withFace right).withFace right) b b A)
private def events := [submit leftLaw same, submit rightLaw sameB,
  submit (decl "restricted-case" sectionGoal) (proof request [ref leftLaw, ref rightLaw])]
#guard (run [] events).bind (fun ds => ds.head?.map fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations)) =
  some ([], [useOf leftLaw, useOf rightLaw])

#print axioms FaceCell.collect
#print axioms Faces.System.overlap
#print axioms Faces.System.restricted
#print axioms Faces.System.common
#print axioms RestrictedCase.plan
#print axioms CommonCase.plan

end Restricted

namespace Change

-- A variable with independently specified values at both endpoints
-- can be used at a type prescribing only the left endpoint.
private def ambient := Γ.withTerm (R right b)
private def src := Faces.more ⟨left, a'⟩ (.last ⟨right, b'⟩)
private def dst := Faces.last ⟨left, a'⟩
private def rev := Faces.more ⟨right, b'⟩ (.last ⟨left, a'⟩)
private def weak := Expr.restrict A' left a'
private def reordered := Expr.restrict A' (.disj right left) (.recOr right b' left a')
private def atLeft := FaceCell.keep (.points [⟨[.zero, .zero], [.eqRefl, .eqRefl]⟩])
private def atRight := FaceCell.keep (.points [⟨[.one, .zero], [.eqRefl, .eqRefl]⟩])
private def other := TopeCert.zeroNeOne (.eqTrans i (.eqSymm (.assume 0)) (.assume 1))
private def compareLeft := conversion (.termRefl a' A') [ha']
private def compareRight := conversion (.termRefl b' A') [hb']
private def apart := conversion (.equalityOnEmpty A' a' b' empty) [ha', hb']
private def apartRev := conversion (.equalityOnEmpty A' b' a' other) [hb', ha']
private def source := [form hc 3, ha', apart, hb']
private def lose : BoundaryChange :=
  ⟨src, dst, A', .zero, .disjIntroL (.assume 0), [[atLeft], [.prune other]], .weaken s⟩
private def forget := Judgment.hasType ambient (s.cast shifted A') weak
private def useWeak (q : BoundaryChange) (cell := compareLeft) :=
  Proof.node (.boundaryChange q) (hs :: (source ++ [ha', cell]))
#guard check forget (useWeak lose)
#guard !check forget (useWeak {lose with coversTarget := .disjIntroR (.assume 0)})
#guard !check forget (useWeak lose compareRight)
#guard !check (.typeEq ambient shifted weak .zero)
  (.node (.boundaryChange {lose with action := .invariant (.assume 0)})
    (source ++ [ha', compareLeft]))

-- Both systems are independently well formed. Replacing just the
-- target value invalidates the retained equation at the left face.
private def mismatch := {lose with target := .last ⟨left, b'⟩}
private def wrong := Judgment.hasType ambient (s.cast shifted A') (.restrict A' left b')
#guard check (.isType ambient (.restrict A' left b') .zero)
  (.node (.boundaries ⟨mismatch.target, A', .zero, .form⟩ 0) [form hc 3, hb'])
#guard !check wrong
  (.node (.boundaryChange mismatch) (hs :: (source ++ [hb', apart])))

-- A reordering gives two different expressions with identical coverage.
private def swap (φ ψ : Tope) := TopeCert.disjElim φ ψ (.assume 0)
  (.disjIntroR (.assume 0)) (.disjIntroL (.assume 0))
private def permute : BoundaryChange :=
  ⟨src, rev, A', .zero, swap right left, [[.prune empty, atLeft], [atRight, .prune other]],
    .invariant (swap left right)⟩
private def equivalent := Judgment.typeEq ambient shifted reordered .zero
private def reorder (q := permute) (eq := compareLeft) :=
  Proof.node (.boundaryChange q) (source ++ [hb', apartRev, ha', eq, compareRight])
#guard check equivalent (reorder permute)
#guard !check equivalent (reorder {permute with action := .invariant (.assume 0)})
#guard !check equivalent (reorder {permute with coversTarget := .assume 0})
#guard !check equivalent (reorder permute compareRight)
#guard !check (.typeEq ambient reordered shifted .zero) (reorder permute)

-- The two actions differ in dependency classification. A reference to
-- a section is an ordinary premise, the named corner law a conversion.
private def named := decl "section-arg" (.hasType ambient s shifted)
private def law := decl "left-law" (.termEq ((ambient.withFace left).withFace left) a' a' A')
private def history := [submit named hs, submit law compareLeft,
  submit (decl "weak" forget) (.node (.boundaryChange lose)
    (ref named :: (source ++ [ha', ref law]))),
  submit (decl "swap" equivalent) (reorder permute (ref law))]
#guard (run [] history).map (fun ds => ds.map (fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations))) =
  some [([], [useOf law]), ([useOf named], [useOf law]), ([], []), ([], [])]

#print axioms Faces.System.compareBoundary
#print axioms Faces.System.weakenSection
#print axioms Faces.System.invariant
#print axioms Alignment.check
#print axioms BoundaryChange.plan

end Change

#print axioms Faces.System.formation
#print axioms Faces.System.introduce
#print axioms BoundaryStep.admitted
#print axioms Faces.System.prescribed
#print axioms Faces.System.computeAfter
#print axioms BoundaryStep.plan

end BoundaryTests
