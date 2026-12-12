import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace FacesTests

private def Γ : Context := ⟨[], [], []⟩
private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker L).verify
private def T := Expr.unitType
private def t := Expr.unit
private def base := Proof.node (.core .base)
private def U := Proof.node .unitType [base]
private def u := Proof.node .unit [base]
private def a : FaceArm := ⟨.top, t⟩
private def one := Faces.last a
private def both := Faces.more a one
private def cover := TopeCert.disjIntroR .topIntro
private def eqT := Proof.node (.core (.conversion (.termRefl t T))) [u]
private def request (b : Faces) (c : TopeCert)
    (pick : Option (FaceArm × TopeCert) := none) : FaceStep :=
  ⟨b, T, .zero, c, pick⟩
private def pick := some (a, TopeCert.topIntro)
private def step (q : FaceStep) (cs : List Proof) (extra := 0) :=
  let pts := q.branches.arms.map fun _ => GuardWitness.mk [] [.topIntro]
  Proof.node (.faceList q (.points pts) extra) cs

-- A singleton compiles to the original term. Even though the guard
-- disappears from the result, both scope and coverage remain necessary.
private def single := request one .topIntro
private def j := Judgment.hasType Γ t T
#guard check j (step single [U, u])
#guard check (.termEq Γ t t T) (step {single with compute := pick} [U, u])
#guard !check j (step (request (.last ⟨.bot, t⟩) .topIntro) [U, u])
#guard !check j (step (request (.last ⟨.eq (.var 0) (.var 0), t⟩) .eqRefl) [U, u])
#guard !check j (step single [u])
#guard !check j (step single [U, u, u])
#guard !(checker {L with height := 0}).verify j (step single [U, u])

-- Keep the term and result fixed. A true but unlisted guard, a false
-- certificate, or a missing overlap must fail at this same request.
private def compute := request both cover pick
private def target := Judgment.termEq Γ (.recOr .top t .top t) t T
private def proofs := [U, u, eqT, u]
#guard check target (step compute proofs)
#guard !check target (step {compute with compute := some (⟨.eq .zero .zero, t⟩, .eqRefl)} proofs)
#guard !check target (step {compute with compute := some (a, .assume 0)} proofs)
#guard !check target (step {compute with coverage := .topIntro} proofs)
#guard !check target (step compute [U, u, u])
#guard !check target (step compute [U, u, u, eqT])

-- At every nonterminal branch the overlap is t = the entire suffix.
-- Build that proof by selecting an active branch of the suffix.
private def copies : Nat → Faces
  | 0 => one
  | n+1 => .more a (copies n)
private def covered : Nat → TopeCert
  | 0 => .topIntro
  | _+1 => .disjIntroL .topIntro
private def children : Nat → List Proof
  | 0 => [u]
  | n+1 =>
    let tail := children n
    let beta := step (request (copies n) (covered n) pick) (U :: tail) 2
    let eq := Proof.node (.core (.conversion (.termSymm (copies n).term t T))) [beta]
    u :: eq :: tail
private def four := request (copies 3) (covered 3)
private def right := Expr.recOr .top t .top t
private def nested := Expr.recOr .top t (.disj .top (.disj .top .top))
  (.recOr .top t (.disj .top .top) right)
#guard check (.hasType Γ nested T) (step four (U :: children 3))
#guard check (.termEq Γ nested t T) (step {four with compute := pick} (U :: children 3))
#guard !check (.hasType Γ nested T) (step four (U :: u :: eqT :: children 2))

-- The branch proof is used twice. A computation request charges both
-- occurrences to conversion, in order around the overlap comparison.
private def decl (n : String) (goal : Judgment) : DeclarationInstance :=
  ⟨⟨"test", "recOR", "module", [], n⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], goal⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩
private def arm := decl "arm" (.hasType (Γ.withFace .top) t T)
private def overlap := decl "overlap" (.termEq ((Γ.withFace .top).withFace .top) t t T)
private def history := [submit arm u, submit overlap eqT,
  submit (decl "result" target) (step compute [U, ref arm, ref overlap, ref arm])]
#guard (run [] history).bind (fun ds => ds.head?.map fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations)) =
  some ([], [useOf arm, useOf overlap, useOf arm])
#guard (run [] history.reverse).isNone

#print axioms Faces.Result.agree
#print axioms FaceStep.plan
#print axioms Rule.planAt

end FacesTests
