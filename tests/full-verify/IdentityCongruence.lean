import RzkCore.FullVerify
import Semantics.CoreSoundness

open RzkCore RzkCore.FullVerify

namespace IdentityCongruenceTests

private def check := (checker ⟨0, fun _ => 0, 2⟩).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def conv (r : ConversionRule) (cs : List Proof) := core (.conversion r) cs
private def T := Expr.unitType
private def t := Expr.unit
private def x := Expr.var 0
private def U (c : Proof) := Proof.node .unitType [c]
private def u (c : Proof) := Proof.node .unit [c]
private def extend (c : Proof) := core (.extend T .zero) [c, U c]
private def P (y : Expr) := Expr.id T t y
private def form (c : Proof) (y : Expr) (hy : Proof) := core (.id T t y .zero) [U c, u c, hy]
private def binder (c : Proof) := form (extend c) x (core (.var 0 T) [extend c])

-- f : (y : Unit) → Id Unit unit y, x : Unit. Both paths f x and f unit are neutral.
private def F := Expr.pi T (P x)
private def f := Expr.var 1
private def Γ := (Context.withTerm ⟨[], [], []⟩ F).withTerm T
private def ctx :=
  let c := core .base
  extend (core (.extend F .zero) [c, core (.pi T (P x) .zero .zero .zero) [U c, binder c]])
private def hx := core (.var 0 T) [ctx]
private def ht := u ctx
private def xt := conv (.unitEta x) [hx]
private def tx := conv (.termSymm x t T) [xt]

-- Compare reflexivities only after transporting the right one to the left type.
private def r := Expr.refl t
private def s := Expr.refl x
private def hr := core (.refl T t .zero) [U ctx, ht]
private def rawS := core (.refl T x .zero) [U ctx, hx]
private def hs :=
  let eq := conv (.idCongr T T x t x t .zero)
    [core (.id T x x .zero) [U ctx, hx, hx], form ctx t ht, conv (.typeRefl T .zero) [U ctx], xt, xt]
  conv (.transport s (.id T x x) (P t) .zero) [rawS, eq]
private def reflRule := ConversionRule.reflCongr T t x
private def rs := conv reflRule [hr, hs, tx]
private def reflGoal := Judgment.termEq Γ r s (P t)
#guard check (.hasType Γ s (.id T x x)) rawS
#guard check reflGoal rs
#guard !check reflGoal (conv reflRule [hr, rawS, tx])
#guard !check reflGoal (conv reflRule [hs, hs, tx])
#guard !check reflGoal (conv reflRule [hr, hs, xt])
#guard !check reflGoal (conv reflRule [hr, hs])
#guard !check reflGoal (conv reflRule [hr, hs, tx, tx])
#guard !check (.termEq Γ r s (.id T x x)) rs

-- B(y,p) = Id (Id Unit unit y) p p. The branch, left result and right
-- result all have syntactically distinct types.
private def B (y p : Expr) := Expr.id (P y) p p
private def motive := B (.var 1) (.var 0)
private def formB (c : Proof) (y p : Expr) (hy hp : Proof) :=
  core (.id (P y) p p .zero) [form c y hy, hp, hp]
private def motiveProof :=
  let c := core (.extend (P x) .zero) [extend ctx, binder ctx]
  formB c (.var 1) (.var 0) (core (.var 1 T) [c]) (core (.var 0 (P x)) [c])

-- Apply reflexivity congruence again, this time to the methods at B(unit,refl unit).
private def d := Expr.refl r
private def e := Expr.refl s
private def hd := core (.refl (P t) r .zero) [form ctx t ht, hr]
private def he :=
  let raw := core (.refl (P t) s .zero) [form ctx t ht, hs]
  let sr := conv (.termSymm r s (P t)) [rs]
  let eq := conv (.idCongr (P t) (P t) s r s r .zero)
    [formB ctx t s ht hs, formB ctx t r ht hr, conv (.typeRefl (P t) .zero) [form ctx t ht], sr, sr]
  conv (.transport e (B t s) (B t r) .zero) [raw, eq]
private def methods := conv (.reflCongr (P t) r s) [hd, he, rs]
#guard check (.termEq Γ d e (B t r)) methods

private def p := Expr.app f x
private def q := Expr.app f t
private def hf := core (.var 1 F) [ctx]
private def hp := core (.app T (P x) f x) [hf, hx]
private def hq := core (.app T (P x) f t) [hf, ht]
private def fibers := conv (.familyCongr T (P x) t x .zero .zero) [U ctx, binder ctx, tx]
private def backwards := conv (.typeSymm (P t) (P x) .zero) [fibers]
private def ff := conv (.termRefl f F) [hf]
private def paths := conv (.appCongrAt T (P x) f f x t .zero) [ff, xt, fibers]
private def pathsRight := conv (.termSymm q p (P t))
  [conv (.appCongrAt T (P x) f f t x .zero) [ff, tx, backwards]]
#guard check (.termEq Γ p q (P x)) paths
#guard check (.termEq Γ p q (P t)) pathsRight

private def J (m y z : Expr) := Expr.idElim T t motive m y z
private def elim (m y z : Expr) (hm hy hz : Proof) :=
  core (.idElim T t motive m y z .zero .zero) [U ctx, ht, binder ctx, motiveProof, hm, hy, hz]
private def left := elim d x p hd hx hp
private def rawRight := elim e t q he ht hq
private def right :=
  let eq := conv (.idCongr (P x) (P t) p q p q .zero)
    [formB ctx x p hx hp, formB ctx t q ht hq, backwards, paths, paths]
  conv (.transport (J e t q) (B t q) (B x p) .zero)
    [rawRight, conv (.typeSymm (B x p) (B t q) .zero) [eq]]
private def goal := Judgment.termEq Γ (J d x p) (J e t q) (B x p)
private def rule := ConversionRule.idElimCongr T t motive d e x t p q
private def comparison := conv rule [left, right, methods, xt, paths]
#guard check (.hasType Γ (J e t q) (B t q)) rawRight
#guard check goal comparison
#guard !check goal (conv rule [left, rawRight, methods, xt, paths])
#guard !check goal (conv rule [right, right, methods, xt, paths])
#guard !check goal (conv rule [left, right, conv (.termRefl d (B t r)) [hd], xt, paths])
#guard !check goal (conv rule [left, right, methods, tx, paths])
#guard !check goal (conv rule [left, right, methods, xt, conv (.termRefl p (P x)) [hp]])
#guard !check goal (conv rule [left, right, methods, xt, pathsRight])
#guard !check goal (conv rule [left, right, methods, xt])
#guard !check goal (conv rule [left, right, methods, xt, paths, paths])
#guard !check (.termEq Γ (J d x p) (J e t q) (B t q)) comparison

private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨⟨"local", "sha", "module", [], n⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (h : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨h, []⟩⟩
private def lhs := decl "left" (.hasType Γ (J d x p) (B x p))
private def rhs := decl "right" (.hasType Γ (J e t q) (B x p))
private def branch := decl "methods" (.termEq Γ d e (B t r))
private def ends := decl "endpoints" (.termEq Γ x t T)
private def edge := decl "paths" (.termEq Γ p q (P x))
private def result := submit (decl "comparison" goal)
  (conv rule [ref lhs, ref rhs, ref branch, ref ends, ref edge])
private def history := [submit lhs left, submit rhs right, submit branch methods, submit ends xt]
#guard (run [] (history ++ [submit edge paths, result])).map (fun ds => ds.head?.map (fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations))) =
    some (some ([], [useOf lhs, useOf rhs, useOf branch, useOf ends, useOf edge]))
#guard (run [] (history ++ [result, submit edge paths])).isNone

#print axioms Derivable.termEqTyped
#print axioms Derivable.substTerm
#print axioms Derivable.reindexCube
#print axioms ConversionRule.plan
#print axioms closed_sound
#print axioms Semantics.Initial.Evaluation.fundamental
#print axioms Semantics.Initial.Presentation.sound

end IdentityCongruenceTests
