import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace AdaptTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker L).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def conversion (r : ConversionRule) (cs : List Proof) := core (.conversion r) cs

-- Two unrestricted coordinates and two free terms a,b : A.
private def i := CubeTerm.var 0
private def left := Tope.eq i .zero
private def right := Tope.eq i .one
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

-- S prescribes both endpoints and W only the left. The lifted
-- versions are annotations in the body of a function out of S or W.
private def S := Expr.restrict A (.disj left right) (.recOr left a right b)
private def W := Expr.restrict A left a
private def a' := Expr.var 2
private def b' := Expr.var 1
private def A' := Expr.var 3
private def S' := Expr.restrict A' (.disj left right) (.recOr left a' right b')
private def W' := Expr.restrict A' left a'
private def empty := TopeCert.zeroNeOne (.eqTrans i (.eqSymm (.assume 1)) (.assume 0))
private def emptyRev := TopeCert.zeroNeOne (.eqTrans i (.eqSymm (.assume 0)) (.assume 1))
private def eq := conversion (.equalityOnEmpty A a b empty) [ha, hb]
private def hS := Proof.node (.boundaries
  ⟨.more ⟨left, a⟩ (.last ⟨right, b⟩), A, .zero, .form⟩ 0) [hA, ha, eq, hb]
private def hW := Proof.node (.boundaries ⟨.last ⟨left, a⟩, A, .zero, .form⟩ 0) [hA, ha]
private def ext (T : Expr) (p : Proof) := core (.extend T .zero) [ctx, p]
private def haAt (c : Proof) := core (.var 2 (.var 0)) [c]
private def hbAt (c : Proof) := core (.var 1 (.var 1)) [c]
private def src := Faces.more ⟨left, a'⟩ (.last ⟨right, b'⟩)
private def dst := Faces.last ⟨left, a'⟩
private def rows (c : Proof) := [form c 3, haAt c,
  conversion (.equalityOnEmpty A' a' b' empty) [haAt c, hbAt c], hbAt c]
private def hS' (c : Proof) :=
  Proof.node (.boundaries ⟨src, A', .zero, .form⟩ 0) (rows c)
private def hW' (c : Proof) :=
  Proof.node (.boundaries ⟨dst, A', .zero, .form⟩ 0) [form c 3, haAt c]
private def idTerm (T : Expr) := Expr.lam T (.var 0)
private def identity (T T' : Expr) (h : Proof) (h' : Proof → Proof) :=
  let c := ext T h
  core (.lam T T' (.var 0) .zero .zero) [h, h' c, core (.var 0 T) [c]]
private def strong := identity S S' hS hS'
private def weak := identity W W' hW hW'
private def keep := FaceCell.keep (.points [⟨[.zero, .zero], [.eqRefl, .eqRefl]⟩])
private def lower := Adapt.restrict src dst A' .zero (.disjIntroL (.assume 0))
  [[keep], [.prune emptyRev]]
private def c := ext S hS
private def same := conversion (.termRefl a' A') [haAt c]
private def evidence := rows c ++ [haAt c, same]
private def applyId (T x : Expr) := Expr.app (idTerm T) x
private def x := Expr.var 0
private def target := Expr.pi S W'
private def adapt (T T' : Expr) (arg res : Adapt) (f : Proof) (cs := evidence) :=
  Proof.node (.adapt (idTerm T) (.pi T T') target (.pi .zero .zero arg res))
    (f :: hS :: hW' c :: cs)
private def covariant := Judgment.hasType Γ
  (.lam S ((applyId S' x).cast S' A')) target
private def contra := Judgment.hasType Γ
  (.lam S (applyId W' (x.cast S' A'))) target

#guard check (.hasType Γ (idTerm S) (.pi S S')) strong
#guard check (.hasType Γ (idTerm W) (.pi W W')) weak
#guard check covariant (adapt S S' .same lower strong)
#guard check contra (adapt W W' lower .same weak)
#guard !check covariant (adapt S S' lower .same strong)
#guard !check contra (adapt W W' .same lower weak)
#guard !check contra (adapt W W' .same .same weak [])
#guard !check contra (adapt W W' lower .same weak (rows c ++ [haAt c]))
#guard !check (.hasType Γ (.lam S (applyId W' x)) target) (adapt W W' lower .same weak)

-- Dropping all prescriptions targets the bare underlying type.
private def forget := Proof.node (.adapt (idTerm S) (.pi S S') (.pi S A')
  (.pi .zero .zero .same (.forget .zero))) [strong, hS, form c 3, form c 3,
    .node (.facePairs ⟨src, A', .zero, .assume 0, none⟩
      (.points [⟨[.zero, .zero], [.eqRefl, .disjIntroL .eqRefl]⟩,
        ⟨[.one, .zero], [.eqRefl, .disjIntroR .eqRefl]⟩]) 0) (rows c)]
#guard check (.hasType Γ (.lam S ((applyId S' x).cast S' A')) (.pi S A')) forget

-- The restriction cast sits beneath a fresh binder. The equation is
-- available only there, while f is consumed at the original site.
private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨⟨"test", "pinned", "module", [], n⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩
private def fn := decl "function" (.hasType Γ (idTerm W) (.pi W W'))
private def corner := decl "left-corner"
  (.termEq (((Γ.withTerm S).withFace left).withFace left) a' a' A')
private def history := [submit fn weak, submit corner same,
  submit (decl "adapted" contra)
    (adapt W W' lower .same (ref fn) (rows c ++ [haAt c, ref corner]))]
#guard (run [] history).bind (fun ds => ds.head?.map fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations)) =
  some ([useOf fn], [useOf corner])
#guard (run [] history.reverse).isNone

-- A directed comparison alone cannot supply invariant equality.
private def reflect := conversion (.typeRefl S' .zero) [hS' c]
#guard check (.hasType Γ (.lam S ((applyId S' x).cast S' S')) (.pi S S'))
  (.node (.adapt (idTerm S) (.pi S S') (.pi S S') (.pi .zero .zero .same (.cast .zero)))
    [strong, hS, hS' c, reflect])
#guard !check (.hasType Γ (.lam S ((applyId S' x).cast S' W')) target)
  (adapt S S' .same (.cast .zero) strong [reflect])

#print axioms Adapt.compile
#print axioms Adapt.plan

end AdaptTests
