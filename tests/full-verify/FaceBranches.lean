import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace FaceBranchTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker L).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def conversion (r : ConversionRule) (cs : List Proof) := core (.conversion r) cs

-- Given i = 0 or i = 1, use the directed cover of j,k on the second
-- endpoint. The two right faces meet along j = k.
private def i := CubeTerm.var 0
private def left := Tope.eq i .zero
private def right := Tope.eq i .one
private def le := Tope.le (.var 1) (.var 2)
private def ge := Tope.le (.var 2) (.var 1)
private def middle := Tope.conj right le
private def last := Tope.conj right ge
private def suffix := Tope.disj middle last
private def coverage (n : Nat) := TopeCert.disjElim left right (.assume n)
  (.disjIntroL (.assume 0))
  (.disjIntroR (.disjElim le ge .leTotal
    (.disjIntroL (.conjIntro (.assume 1) (.assume 0)))
    (.disjIntroR (.conjIntro (.assume 1) (.assume 0)))))

-- A : U₀, a b : A. No equality between a and b is assumed.
private def U := Expr.univ .zero
private def Γ : Context :=
  ⟨[.interval, .interval, .interval], [.disj left right], [(.id, .var 1), (.id, .var 0), (.id, U)]⟩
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
private def idB := Expr.app (.lam A (.var 0)) b
private def ext := core (.extend A .zero) [ctx, hA]
private def arg := core (.var 0 A) [ext]
private def applied := core (.app A (.var 3) (.lam A (.var 0)) b)
  [core (.lam A (.var 3) (.var 0) .zero .zero) [hA, form ext 3, arg], hb]
private def beta := conversion (.termSymm idB b A)
  [conversion (.piBeta A (.var 3) (.var 0) b .zero .zero) [hA, form ext 3, arg, hb]]

private def tail (v : Expr) := Expr.recOr middle v last idB
private def term (v : Expr) := Expr.recOr left a suffix (tail v)
private def emptyFromEndpoints (n : Nat) (r : TopeCert) :=
  TopeCert.zeroNeOne (.eqTrans i (.eqSymm (.assume n)) r)
private def disjoint := emptyFromEndpoints 1 (.disjElim middle last (.assume 0)
  (.conjElimL le (.assume 0)) (.conjElimL ge (.assume 0)))

-- In the head overlap the suffix is typed under the additional i = 0
-- assumption. It is safe to use disjointness even inside this suffix.
private def onEmpty (v : Expr) (hv : Proof) :=
  conversion (.equalityOnEmpty A v idB (emptyFromEndpoints 3 (.conjElimL le (.assume 1)))) [hv, applied]
private def headEq (v : Expr) (hv : Proof) :=
  let rest := core (.recOr A v idB middle last .zero (.assume 0)) [hA, hv, applied, onEmpty v hv]
  conversion (.equalityOnEmpty A a (tail v) disjoint) [ha, rest]

private def third : FaceArm := ⟨last, idB⟩
-- Each original branch meets the source context. The second and third
-- witnesses choose the same diagonal, independently of later refinement.
private def admission := Admission.points [
  ⟨[.zero, .zero, .zero], [.eqRefl, .disjIntroL .eqRefl]⟩,
  ⟨[.one, .zero, .zero], [.conjIntro .eqRefl .leRefl, .disjIntroR .eqRefl]⟩,
  ⟨[.one, .zero, .zero], [.conjIntro .eqRefl .leRefl, .disjIntroR .eqRefl]⟩]
private def tree (v : Expr) (hv eq : Proof) (pick : Option (FaceArm × TopeCert) := none)
    (head : Proof := headEq v hv) :=
  let arms := Faces.more ⟨left, a⟩ (.more ⟨middle, v⟩ (.last third))
  let n := if pick.isSome then 1 else 0
  Proof.node (.faceList ⟨arms, A, .zero, coverage 0, pick⟩ admission n) [hA, ha, head, hv, eq, applied]

#guard check (.hasType Γ (term b) A) (tree b hb beta)
#guard check (.termEq (Γ.withFace last) (term b) idB A) (tree b hb beta (some (third, .assume 0)))
#guard check (.termEq (Γ.withFace middle) (term b) b A)
  (tree b hb beta (some (⟨middle, b⟩, .assume 0)))
#guard !check (.termEq (Γ.withFace middle) (term b) idB A)
  (tree b hb beta (some (third, .assume 0)))

-- Replacing b by a still gives a valid head overlap. Its proof of
-- emptiness cannot be reused on the inhabited diagonal of the suffix.
private def outer := (Γ.withFace left).withFace suffix
private def intersection (g : Context) := (g.withFace middle).withFace last
#guard check (.termEq outer a (tail a) A) (headEq a ha)
#guard check (.termEq (intersection outer) a idB A) (onEmpty a ha)
#guard !check (.termEq (intersection Γ) a idB A) (onEmpty a ha)
#guard !check (.hasType Γ (term a) A) (tree a ha (onEmpty a ha))

-- The pairwise layout uses three individual comparisons. Nothing
-- in these children mentions the compiled suffix term.
private def firstMiddle := conversion
  (.equalityOnEmpty A a b (emptyFromEndpoints 1 (.conjElimL le (.assume 0)))) [ha, hb]
private def firstLast := conversion
  (.equalityOnEmpty A a idB (emptyFromEndpoints 1 (.conjElimL ge (.assume 0)))) [ha, applied]
private def pairs (cs : List Proof) (pick : Option (FaceArm × TopeCert) := none) :=
  let arms := Faces.more ⟨left, a⟩ (.more ⟨middle, b⟩ (.last third))
  Proof.node (.facePairs ⟨arms, A, .zero, coverage 0, pick⟩ admission
    (if pick.isSome then 1 else 0)) cs
private def rows := [hA, ha, firstMiddle, firstLast, hb, beta, applied]
#guard check (.hasType Γ (term b) A) (pairs rows)
#guard check (.termEq (Γ.withFace last) (term b) idB A)
  (pairs rows (some (third, .assume 0)))
#guard !check (.hasType Γ (term b) A) (pairs [hA, ha, firstMiddle, firstLast, hb, applied])
#guard !check (.hasType Γ (term b) A)
  (pairs [hA, ha, firstMiddle, firstLast, hb, onEmpty b hb, applied])
#guard !check (.hasType Γ (term b) A)
  (pairs [hA, ha, firstMiddle, firstMiddle, hb, beta, applied])

private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨⟨"test", "pinned", "module", [], n⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩
private def branch := decl "middle" (.hasType (Γ.withFace middle) b A)
private def agreement := decl "diagonal" (.termEq (intersection Γ) b idB A)
private def result := decl "choice" (.hasType Γ (term b) A)
-- The named branch is available only in its original local context.
-- Replay its typing independently inside the head overlap.
private def history (d : DeclarationInstance) := [submit d hb, submit agreement beta,
  submit result (tree b (ref d) (ref agreement) none (headEq b hb))]
#guard (run [] (history branch)).map (fun ds => ds.map (fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations))) =
  some [([useOf branch], [useOf agreement]), ([], []), ([], [])]
#guard (run [] (history (decl "middle" (.hasType (Γ.withFace last) b A)))).isNone

private def pairHistory := [submit branch hb, submit agreement beta,
  submit result (pairs [hA, ha, firstMiddle, firstLast, ref branch, ref agreement, applied])]
#guard (run [] pairHistory).bind (fun ds => ds.head?.map fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations)) =
  some ([useOf branch], [useOf agreement])

#print axioms Faces.glue
#print axioms Faces.compareOnUnion
#print axioms Faces.assemble
#print axioms FaceLayout.compile
#print axioms Faces.coherent
#print axioms Faces.derive

end FaceBranchTests
