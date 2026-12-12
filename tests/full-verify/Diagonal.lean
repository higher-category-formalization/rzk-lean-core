import RzkCore.UniverseApplication

open RzkCore RzkCore.FullVerify

namespace DiagonalTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 3⟩
private def check := (checker L).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def base := core .base
private def Γ : Context := ⟨[], [], []⟩
private def u := Expr.univ .zero
private def one := Level.succ .zero
private def formU (c : Proof) := core (.universe .zero) [c]
private def ext (A : Expr) (l : Level) (c h : Proof) := core (.extend A l) [c, h]
private def varType (n : Nat) (c : Proof) :=
  core (.decode (.var n) .zero) [core (.var n u) [c]]

-- X : U₀. P X = X → U₀ lives at 1. The outer predicate former can
-- consume this argument only after raising its input universe.
private def P (n : Nat) := Expr.pi (.var n) u
private def PP (n : Nat) := Expr.pi (P n) u
private def predType (n : Nat) (c : Proof) (j : Level := one) :=
  let h := varType n c
  core (.pi (.var n) u .zero one j) [h, formU (ext (.var n) .zero c h)]
private def doubleType (n : Nat) (c : Proof) :=
  let h := predType n c
  core (.pi (P n) u one one one) [h, formU (ext (P n) one c h)]
private def cx := ext u one base (formU base)
private def Δ := Γ.withTerm u
#guard check (.isContext Δ) cx
#guard check (.isType Δ (P 0) one) (predType 0 cx)
#guard check (.hasType Δ (P 0) (.univ one)) (core (.encode (P 0) one) [predType 0 cx])
#guard !check (.hasType Δ (P 0) u) (core (.encode (P 0) .zero) [predType 0 cx .zero])
#guard (Verify.compile L Δ (.pi (.var 0) u .zero one .zero)).isNone
#guard check (.isType Δ (PP 0) one) (doubleType 0 cx)
example (limits : UniverseLimits) (p : Proof) :
    (checker limits).verify (.hasType Δ (P 0) u) p = false :=
  reject_sameLevelProduct limits Δ .zero (.var 0) u (.inr rfl) p

-- Both functions are well typed. Changing only the domain classifier
-- makes the same argument available to the outer predicate former.
private def outer (i : Level) := Expr.lam (.univ i) (P 0)
private def outerProof (i : Level) :=
  let hi := core (.universe i) [cx]
  let d := ext (.univ i) (.succ i) cx hi
  let h := core (.decode (.var 0) i) [core (.var 0 (.univ i)) [d]]
  let value := core (.pi (.var 0) u i one one) [h, formU (ext (.var 0) i d h)]
  core (.lam (.univ i) (.univ one) (P 0) (.succ i) (.succ one))
    [hi, core (.universe one) [d], core (.encode (P 0) one) [value]]
private def outerApp (i : Level) (arg : Proof) :=
  core (.app (.univ i) (.univ one) (outer i) (P 0)) [outerProof i, arg]
private def applied (i : Level) := Judgment.hasType Δ (.app (outer i) (P 0)) (.univ one)
#guard check (.hasType Δ (outer .zero) (.pi u (.univ one))) (outerProof .zero)
#guard check (.hasType Δ (outer one) (.pi (.univ one) (.univ one))) (outerProof one)
#guard check (applied one) (outerApp one (core (.encode (P 0) one) [predType 0 cx]))
#guard !check (applied .zero) (outerApp .zero (core (.encode (P 0) .zero) [predType 0 cx .zero]))

-- Unfold P in V = Π X : U₀, (P (P X) → X) → P (P X).
private def op := Expr.pi (PP 0) (.var 1)
private def body := Expr.pi op (PP 1)
private def V := Expr.pi u body
private def formV (c : Proof) :=
  let d := ext u one c (formU c)
  let pp := doubleType 0 d
  let h := core (.pi (PP 0) (.var 1) one .zero one)
    [pp, varType 1 (ext (PP 0) one d pp)]
  core (.pi u body one one one)
    [formU c, core (.pi op (PP 1) one one one) [h, doubleType 1 (ext op one d h)]]
private def Γs := Γ.withTerm V
private def cs := ext V one base (formV base)
private def hs := core (.var 0 V) [cs]
private def attempt (A : Expr) (arg : Proof) := core (.app u body (.var 0) A) [hs, arg]
private def appGoal (A : Expr) :=
  Judgment.hasType Γs (.app (.var 0) A) (body.substTerm [] (.single A))
#guard check (.isType Γ V one) (formV base)
#guard check (.hasType Γs (.var 0) V) hs
#guard check (.hasType Γs V (.univ one)) (core (.encode V one) [formV cs])
#guard check (appGoal .unitType) (attempt .unitType
  (core (.encode .unitType .zero) [Proof.node .unitType [cs]]))
#guard !check (appGoal V) (attempt V (core (.encode V .zero) [formV cs]))
example (limits : UniverseLimits) (p : Proof) :
    (checker limits).verify (.hasType Γs V u) p = false :=
  reject_sameLevelProduct limits Γs .zero u body (.inl rfl) p

-- The corrective leak-reverse example at an arbitrary A : U₀ and a : A.
-- The ambient universe and the first endpoint remain fixed. The final
-- endpoint needs equality of codes, even with a checked forgetful map.
private def Γa := Δ.withTerm (.var 0)
private def ca := ext (.var 0) .zero cx (varType 0 cx)
private def A := Expr.var 1
private def a := Expr.var 0
private def ha := core (.var 0 (.var 0)) [ca]
private def R := Expr.restrict A .top a
private def hR := core (.restrict A .top a .zero) [varType 1 ca, core (.faceTerm a A) [ha]]
private def hCode := core (.encode R .zero) [hR]
private def forget := Proof.node (.forget A .top a .zero) [hR]
private def idType (B : Expr) (b : Proof) :=
  core (.id u R B one) [formU ca, hCode, b]
private def cmp (r : ConversionRule) (ps : List Proof) := core (.conversion r) ps
private def carrier := cmp (.typeRefl u one) [formU ca]
private def endpoint := cmp (.termRefl R u) [hCode]
private def target (B : Expr) := Judgment.typeEq Γa (.id u R R) (.id u R B) one
private def compareEnds (B : Expr) (b last : Proof) := cmp (.idCongr u u R R R B one)
  [idType R hCode, idType B b, carrier, endpoint, last]
private def hA := core (.var 1 u) [ca]
#guard check (.isType Γa (.id u R R) one) (idType R hCode)
#guard check (.isType Γa (.id u R A) one) (idType A hA)
#guard check (.typeEq Γa u u one) carrier
#guard check (.termEq Γa R R u) endpoint
#guard check (.subType Γa R A (.lam R (.var 0))) forget
#guard check (target R) (compareEnds R hCode endpoint)
#guard !check (.termEq Γa R A u) forget
#guard !check (target A) (compareEnds A hA forget)

#print axioms Derivable.piUnivMember_bounds
#print axioms FullVerify.reject_sameLevelProduct
#print axioms FullVerify.closed_sound

end DiagonalTests
