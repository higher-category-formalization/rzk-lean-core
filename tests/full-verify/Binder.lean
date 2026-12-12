import RzkCore.FullVerify

open RzkCore RzkCore.FullVerify

namespace BinderReplayTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker L).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def step (q : BinderStep) (cs : List Proof) := Proof.node (.binder q) cs
private def site : Patterns.Span := ⟨1, 2⟩
private def bind (n : String) := Patterns.Pattern.bind site n
private def pair (x y : Patterns.Pattern) := Patterns.Pattern.pair site x y

-- The ambient variable also has type Unit, so even an unsubstituted
-- second type is in scope and well formed at the use site.
private def T := Expr.unitType
private def t := Expr.unit
private def v := Expr.var 0
private def Γ : Context := ⟨[], [], [(.id, T)]⟩
private def U (c : Proof) := Proof.node .unitType [c]
private def extend (c : Proof) := core (.extend T .zero) [c, U c]
private def ctx := extend (core .base)
private def ext := extend ctx
private def var0 (c : Proof) := core (.var 0 T) [c]
private def u := Proof.node .unit [ctx]
private def fiber (x : Expr) := Expr.id T x x
private def B := fiber v
private def formed (c : Proof) := core (.id T v v .zero) [U c, var0 c, var0 c]
private def P := Expr.sigma T B
private def p := Expr.pair t (.refl t)
private def x := Expr.fst p
private def y := Expr.snd p
private def hp := core (.pair T B t (.refl t) .zero .zero)
  [U ctx, formed ext, u, core (.refl T t .zero) [U ctx, u]]
private def destruct (body : BinderBody) : BinderStep :=
  ⟨p, P, pair (bind "x") (bind "y"), body⟩
private def first := destruct (.bound "x")
private def second := destruct (.bound "y")

#guard check (.hasType Γ x T) (step first [hp])
#guard check (.hasType Γ y (fiber x)) (step second [hp])
#guard check (.isType Γ B .zero) (formed ctx)
#guard !check (.hasType Γ y B) (step second [hp])
#guard !check (.hasType Γ y (fiber t)) (step second [hp])
#guard !check (.hasType Γ t T) (step first [hp])
#guard !check (.hasType Γ x T) (step first [])
#guard !check (.hasType Γ x T) (step first [hp, u])

-- Applying f to the first projection substitutes that projection in
-- the codomain. Bound names consume no additional proof children.
private def f := Expr.lam T (.refl v)
private def hf := core (.lam T B (.refl v) .zero .zero)
  [U ctx, formed ext, core (.refl T v .zero) [U ext, var0 ext]]
private def fn := BinderBody.given f (.pi T B)
private def direct := destruct (.app fn (.bound "x"))
#guard check (.hasType Γ (.app f x) (fiber x)) (step direct [hp, hf])
#guard !check (.hasType Γ (.app f x) (fiber t)) (step direct [hp, hf])
#guard !check (.hasType Γ (.app f y) (fiber y))
  (step (destruct (.app fn (.bound "y"))) [hp, hf])

-- A second given term in the argument subtree follows f.
private def g := Expr.lam T v
private def hg := core (.lam T T v .zero .zero) [U ctx, U ext, var0 ext]
private def composed :=
  destruct (.app fn (.app (.given g (.pi T T)) (.bound "x")))
private def gx := Expr.app g x
private def goal := Judgment.hasType Γ (.app f gx) (fiber gx)
#guard check goal (step composed [hp, hf, hg])
#guard !check goal (step composed [hf, hp, hg])
#guard !check goal (step composed [hp, hg, hf])
#guard !check goal (step composed [hp, hf])
#guard !check goal (step composed [hp, hf, hg, u])

-- The tuple ((), y, z) means (((), y), z). Recover the inner
-- dependent type using the first projection of the first projection.
private def triple := Expr.pair p v
private def inner := Expr.fst triple
private def z := Expr.snd triple
private def hP := core (.sigma T B .zero .zero .zero) [U ctx, formed ext]
private def hTriple := core (.pair P T p v .zero .zero)
  [hP, U (core (.extend P .zero) [ctx, hP]), hp, var0 ctx]
private def tripleStep (pat : Patterns.Pattern) (n : String) : BinderStep :=
  ⟨triple, .sigma P T, pat, .bound n⟩
private def tuple := Patterns.tuple site (.unit site) (bind "y") [bind "z"]
private def last (pat : Patterns.Pattern) :=
  check (.hasType Γ z T) (step (tripleStep pat "z") [hTriple])
#guard last tuple
#guard check (.hasType Γ (.snd inner) (fiber (.fst inner)))
  (step (tripleStep tuple "y") [hTriple])
#guard !check (.hasType Γ (.snd inner) (fiber x))
  (step (tripleStep tuple "y") [hTriple])
#guard last (pair (pair (bind "_") (bind "_")) (bind "z"))
#guard !last (pair (pair (bind "a") (bind "a")) (bind "z"))
#guard !last (pair (pair (bind "z") (bind "_")) (bind "z"))
#guard !last (pair (bind "") (bind "z"))
#guard !last (pair (.unit site) (bind "z"))
#guard !last (pair (pair (pair (bind "a") (bind "b")) (bind "_")) (bind "z"))
#guard !check (.hasType Γ x T)
  (step {first with pattern := pair (bind "_") (bind "y"), body := .bound "_"} [hp])
#guard !check (.hasType Γ x T) (step (destruct (.bound "missing")) [hp])

-- A unit pattern may discard a variable of type Unit. A body that
-- ignores every component must still account for the subject once.
private def discard : BinderStep := ⟨v, T, .unit site, .given t T⟩
#guard check (.hasType Γ t T) (step discard [var0 ctx, u])
#guard !check (.hasType Γ t T) (step discard [u])
#guard !check (.hasType Γ t T) (step discard [u, u])
#guard !check (.hasType Γ t T) (step {discard with pattern := pair (bind "_") (bind "_")}
  [var0 ctx, u])

#print axioms BinderStep.plan
#print axioms Rule.planAt

end BinderReplayTests
