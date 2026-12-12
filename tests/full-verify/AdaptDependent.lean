import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace DependentAdaptTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker L).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs

-- A : U, a : A. The number n counts ordinary binders newer than a.
private def U := Expr.univ .zero
private def A (n : Nat) := Expr.var (n + 1)
private def a (n : Nat) := Expr.var n
private def face := Tope.eq (.var 0) .zero
private def R (n : Nat) := Expr.restrict (A n) face (a n)
private def forget (n : Nat) (v : Expr) := v.cast (R n) (A n)
private def root : Context := ⟨[.interval], [], [(.id, .var 0), (.id, U)]⟩
private def hA (c : Proof) (n : Nat) :=
  core (.decode (A n) .zero) [core (.var (n + 1) U) [c]]
private def ha (c : Proof) (n : Nat) := core (.var n (.var 0)) [c]
private def hR (c : Proof) (n : Nat) :=
  core (.restrict (A n) face (a n) .zero) [hA c n, ha c n]
private def weaken (c : Proof) (n : Nat) (v : Expr) (hv : Proof) :=
  core (.forget (A n) face (a n) v .zero) [hA c n, hR c n, hv]
private def initial :=
  let b := core .base
  let d := core (.extend U (.succ .zero)) [b, core (.universe .zero) [b]]
  core (.extend (.var 0) .zero) [d, core (.decode (.var 0) .zero) [core (.var 0 U) [d]]]

-- f : (u : A) → Σ (r : R), Id A u (forget r).
private def sourceBody (n : Nat) := Expr.id (A n) (.var 1) (forget n (.var 0))
private def source (n : Nat) :=
  Expr.pi (A n) (.sigma (R (n+1)) (sourceBody (n+2)))
private def hSource :=
  let d := core (.extend (A 0) .zero) [initial, hA initial 0]
  let e := core (.extend (R 1) .zero) [d, hR d 1]
  let u := core (.var 1 (A 0)) [e]
  let r := core (.var 0 (R 1)) [e]
  let h := core (.id (A 2) (.var 1) (forget 2 (.var 0)) .zero)
    [hA e 2, u, weaken e 2 (.var 0) r]
  let p := core (.sigma (R 1) (sourceBody 2) .zero .zero .zero) [hR d 1, h]
  core (.pi (A 0) (.sigma (R 1) (sourceBody 2)) .zero .zero .zero) [hA initial 0, p]
private def Γ := root.withTerm (source 0)
private def ctx := core (.extend (source 0) .zero) [initial, hSource]
private def f := Expr.var 0
private def hf := core (.var 0 (source 0)) [ctx]
#guard check (.hasType Γ f (source 1)) hf

-- Target (x : R) → Σ (y : A), Id A (forget x) y.
-- The function argument travels backwards, the first component forwards.
private def target (D : Expr) := Expr.pi (R 1) (.sigma (A 2) D)
private def withX := core (.extend (R 1) .zero) [ctx, hR ctx 1]
private def withY := core (.extend (A 2) .zero) [withX, hA withX 2]
private def x := forget 3 (.var 1)
private def y := Expr.var 0
private def hx := weaken withY 3 (.var 1) (core (.var 1 (R 1)) [withY])
private def hy := core (.var 0 (A 2)) [withY]
private def D := Expr.id (A 3) x y
private def hD := core (.id (A 3) x y .zero) [hA withY 3, hx, hy]
private def family (B : Expr) (h : Proof) :=
  core (.sigma (A 2) B .zero .zero .zero) [hA withX 2, h]
private def children :=
  [hf, hR ctx 1, family D hD, hA withX 2, ha withX 2,
   hA withX 2, hD, hA withX 2, ha withX 2]
private def request := Adapt.pi .zero .zero (.forget .zero)
  (.sigma .zero .zero (.forget .zero) .same)
private def adapt (cs : List Proof) := Proof.node (.adapt f (source 1) (target D) request) cs
private def pairAt (g : Expr) := Expr.app g (forget 2 (.var 0))
private def result (g : Expr) :=
  Expr.lam (R 1) (.pair (forget 2 (.fst (pairAt g))) (.snd (pairAt g)))
private def goal := Judgment.hasType Γ (result (.var 1)) (target D)

#guard check goal (adapt children)
#guard !check (.hasType Γ (result (.var 0)) (target D)) (adapt children)
#guard !check goal (adapt (children.take 8))
#guard !check goal (adapt (children ++ [hf]))
#guard !check goal (adapt (children.set 6 (family D hD)))

-- Each alternate target is well formed, but one endpoint now uses
-- the ambient a. Neither substituted fiber matches the source exactly.
private def fiberStatus (l r : Expr) (hl hr : Proof) :=
  let B := Expr.id (A 3) l r
  let h := core (.id (A 3) l r .zero) [hA withY 3, hl, hr]
  let formed := core (.pi (R 1) (.sigma (A 2) B) .zero .zero .zero)
    [hR ctx 1, family B h]
  (check (.isType Γ (target B) .zero) formed,
   (request.plan L Γ f (source 1) (target B)).isSome)
#guard fiberStatus x y hx hy = (true, true)
#guard fiberStatus (a 3) y (ha withY 3) hy = (true, false)
#guard fiberStatus x (a 3) hx (ha withY 3) = (true, false)

-- A second free function g : A → A → A is shifted under two binders.
-- The cast leaf postpones comparison, so a dangling domain variable
-- fails specifically at the inner Π scope check during planning.
private def binary (n : Nat) := Expr.pi (A n) (.pi (A (n+1)) (A (n+2)))
private def under (c : Proof) (n : Nat) := core (.extend (A n) .zero) [c, hA c n]
private def arrow (c : Proof) (n : Nat) :=
  core (.pi (A n) (A (n+1)) .zero .zero .zero) [hA c n, hA (under c n) (n+1)]
private def binaryCtx :=
  let formed := core (.pi (A 0) (.pi (A 1) (A 2)) .zero .zero .zero)
    [hA initial 0, arrow (under initial 0) 1]
  core (.extend (binary 0) .zero) [initial, formed]
private def Δ := root.withTerm (binary 0)
private def nested := Adapt.pi .zero .zero .same (.pi .zero .zero (.cast .zero) .same)
private def adapted :=
  let d := under binaryCtx 1
  let e := under d 2
  let g := core (.var 0 (binary 0)) [binaryCtx]
  let eq := core (.conversion (.typeRefl (A 3) .zero)) [hA e 3]
  Proof.node (.adapt (.var 0) (binary 1) (binary 1) nested)
    [g, hA binaryCtx 1, arrow d 2, hA d 2, hA e 3, eq]
private def shifted (i : Nat) :=
  let y' := (Expr.var 0).cast (A 3) (A 3)
  Expr.lam (A 1) (.lam (A 2) (.app (.app (.var i) (.var 1)) y'))
#guard check (.hasType Δ (shifted 2) (binary 1)) adapted
#guard !check (.hasType Δ (shifted 1) (binary 1)) adapted
private def domain (n : Nat) :=
  let T := Expr.pi (A 1) (.pi (.var n) (A 3))
  (nested.plan L Δ (.var 0) (binary 1) T).isSome
#guard domain 3
#guard !domain 4

#print axioms Adapt.compile
#print axioms Adapt.plan

end DependentAdaptTests
