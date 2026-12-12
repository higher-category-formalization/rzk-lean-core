import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace DependentPathReplayTests

private def origin (n : String) : DeclarationId :=
  ⟨"local", "test", "tests/paths/positive.rzk", [], n⟩
private def base : PathData.Term := .app (.point 0) .nil
private def circle : PathData.Signature :=
  ⟨⟨origin "circle", 0, false, [⟨"base", [], ⟨[], none⟩⟩]⟩, [], "loop", [],
    origin "circle", [], 1, base, base⟩
private def loop := PathData.equation (PathData.generic circle) .induction

private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def conversion (r : ConversionRule) (cs : List Proof) := core (.conversion r) cs
private def T := Expr.unitType
private def t := Expr.unit
private def U (c : Proof) := Proof.node .unitType [c]
private def u (c : Proof) := Proof.node .unit [c]
private def extend (c : Proof) := core (.extend T .zero) [c, U c]
private def pathBinder := Expr.id T t (.var 0)
private def binder (c : Proof) :=
  let d := extend c
  core (.id T t (.var 0) .zero) [U d, u d, core (.var 0 T) [d]]
private def withPath (c : Proof) := core (.extend pathBinder .zero) [extend c, binder c]

-- i is the index of the family C. The section f is one binder newer.
private def C := Expr.pi T (.univ .zero)
private def fiber (i : Nat) (x : Expr) := Expr.app (.var i) x
private def F := Expr.pi T (fiber 1 (.var 0))
private def value (i : Nat) (x : Expr) := Expr.app (.var (i-1)) x
private def form (c : Proof) (i : Nat) (x : Expr) (h : Proof) :=
  core (.decode (fiber i x) .zero)
    [core (.app T (.univ .zero) (.var i) x) [core (.var i C) [c], h]]
private def applySection (c : Proof) (i : Nat) (x : Expr) (h : Proof) :=
  core (.app T (fiber (i+1) (.var 0)) (.var (i-1)) x) [core (.var (i-1) F) [c], h]

-- The inner J produces a function C t → C y. In its codomain the
-- endpoint y is under both the path and the function argument.
private def inner (i : Nat) := Expr.pi (fiber (i+2) t) (fiber (i+3) (.var 2))
private def ident (i : Nat) := Expr.lam (fiber i t) (.var 0)
private def action (i : Nat) (y p : Expr) := Expr.idElim T t (inner i) (ident i) y p
private def moved (i : Nat) (y p : Expr) := Expr.app (action i y p) (value i t)
private def relation (i : Nat) (y p : Expr) :=
  Expr.id (fiber i y) (moved i y p) (value i y)
private def motive (c : Proof) (i : Nat) :=
  let d := withPath c
  let dom := form d (i+2) t (u d)
  let e := core (.extend (fiber (i+2) t) .zero) [d, dom]
  core (.pi (fiber (i+2) t) (fiber (i+3) (.var 2)) .zero .zero .zero)
    [dom, form e (i+3) (.var 2) (core (.var 2 T) [e])]
private def identityArgs (c : Proof) (i : Nat) :=
  let dom := form c i t (u c)
  let d := core (.extend (fiber i t) .zero) [c, dom]
  [dom, form d (i+1) t (u d), core (.var 0 (fiber i t)) [d]]
private def innerArgs (c : Proof) (i : Nat) :=
  let lam := core (.lam (fiber i t) (fiber (i+1) t) (.var 0) .zero .zero) (identityArgs c i)
  [U c, u c, binder c, motive c i, lam]
private def formRelation (c : Proof) (i : Nat) (y p : Expr) (hy hp : Proof) :=
  let j := core (.idElim T t (inner i) (ident i) y p .zero .zero) (innerArgs c i ++ [hy, hp])
  let transport := core (.app (fiber i t) (fiber (i+1) (y.renameTerm Nat.succ))
    (action i y p) (value i t)) [j, applySection c i t (u c)]
  core (.id (fiber i y) (moved i y p) (value i y) .zero)
    [form c i y hy, transport, applySection c i y hy]

-- Check C, f, p, then the free branch z : (move p (f t) = f t).
-- Share the checked telescope across the inner and outer J trees.
private def P := Expr.id T t t
private def Z := relation 2 t (.var 0)
private def Γ : Context := ⟨[], [], [(.id, Z), (.id, P), (.id, F), (.id, C)]⟩
private def telescope :=
  let b := core .base
  let k := Level.succ .zero
  let c := core (.extend C k) [b, core (.pi T (.univ .zero) .zero k k)
    [U b, core (.universe .zero) [extend b]]]
  let d := extend c
  let f := core (.extend F .zero) [c, core (.pi T (fiber 1 (.var 0)) .zero .zero .zero)
    [U c, form d 1 (.var 0) (core (.var 0 T) [d])]]
  let p := core (.extend P .zero) [f, core (.id T t t .zero) [U f, u f, u f]]
  core (.extend Z .zero) [p, formRelation p 2 t (.var 0) (u p) (core (.var 0 P) [p])]
private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨origin n, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩
private def contextDecl := decl "parameters" (.isContext Γ)
private def ctx := Proof.ref (.earlier ⟨contextDecl.key, .isContext Γ⟩)
private def test (j : Judgment) (p : Proof) :=
  (run [] [submit contextDecl telescope, submit (decl "result" j) p]).isSome

#guard test (.isContext Γ) ctx

-- At reflexivity the inner J becomes the identity. Apply that equation
-- to f t, then use Π-β to compare the transported endpoint with f t.
private def A := fiber 3 t
private def a := value 3 t
private def r := Expr.refl t
private def p := Expr.var 1
private def hA := form ctx 3 t (u ctx)
private def ha := applySection ctx 3 t (u ctx)
private def hr := core (.refl T t .zero) [U ctx, u ctx]
private def hp := core (.var 1 P) [ctx]
private def innerBeta :=
  conversion (.idBeta T t (inner 3) (ident 3) .zero .zero) (innerArgs ctx 3)
private def moveBeta (q : Expr) :=
  let app := conversion (.appCongr A (fiber 4 t) (action 3 t q) (ident 3) a) [innerBeta, ha]
  let beta := conversion (.piBeta A (fiber 4 t) (.var 0) a .zero .zero)
    (identityArgs ctx 3 ++ [ha])
  conversion (.termTrans (moved 3 t q) (.app (ident 3) a) a A) [app, beta]

#guard test (.termEq Γ (moved 3 t r) a A) (moveBeta r)
-- The surrounding transitivity and application now match p. Only the
-- inner β step still tries to compute as though p were reflexivity.
#guard !test (.termEq Γ (moved 3 t p) a A) (moveBeta p)

private def plain := Expr.id A a a
private def initial := relation 3 t r
private def actual := relation 3 t p
private def raw := core (.refl A a .zero) [hA, ha]
private def anchor :=
  let eq := conversion (.idCongr A A a (moved 3 t r) a a .zero)
    [core (.id A a a .zero) [hA, ha, ha], formRelation ctx 3 t r (u ctx) hr,
     conversion (.typeRefl A .zero) [hA], conversion (.termSymm (moved 3 t r) a A) [moveBeta r],
     conversion (.termRefl a A) [ha]]
  conversion (.transport (.refl a) plain initial .zero) [raw, eq]

#guard test (.hasType Γ (.refl a) plain) raw
#guard test (.hasType Γ (.refl a) initial) anchor
#guard !test (.hasType Γ (.refl a) actual) anchor

-- For the outer J, check the full transported relation in Γ, y, q.
private def family := relation 5 (.var 1) (.var 0)
private def familyProof :=
  let d := withPath ctx
  formRelation d 5 (.var 1) (.var 0) (core (.var 1 T) [d]) (core (.var 0 pathBinder) [d])
private def outer (q : Expr) := Expr.idElim T t family (.refl a) t q
private def outerBeta :=
  conversion (.idBeta T t family (.refl a) .zero .zero)
    [U ctx, u ctx, binder ctx, familyProof, anchor]
#guard test (.termEq Γ (outer r) (.refl a) initial) outerBeta
#guard !test (.termEq Γ (outer p) (.refl a) actual) outerBeta

private def request : PathStep :=
  ⟨circle, .induction, loop, T, .var 3, .var 2, [], [], [t], [a], p, .var 0⟩
private def goal := Judgment.isType Γ (.id actual (outer p) (.var 0)) .zero
private def tree (q : PathStep) (baseCase : Proof) :=
  let branch := core (.var 0 Z) [ctx]
  let points := conversion (.typeRefl actual .zero) [formRelation ctx 3 t p (u ctx) hp]
  let cs := [U ctx, u ctx, u ctx, hp, familyProof, baseCase, branch, points]
  Proof.node (.pathLaw q) cs
#guard test goal (tree request anchor)
#guard !test goal (tree request raw)
#guard !test goal (tree {request with proposed :=
  {loop with relation := {loop.relation with transport := none}}} anchor)
#guard !test (.termEq Γ (outer p) (.var 0) actual) (tree request anchor)

#print axioms PathStep.Ready.independent

end DependentPathReplayTests
