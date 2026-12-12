import RzkCore.DependentPi

/-!
# An extensional value presentation for the initial kernel

Sufficient hypotheses for a class of models, not consequences of a bare
comprehension category. A value need not be a member of *any* type. In
particular there is no untyped beta law for arbitrary functions on V.
The extensionality laws inspect a family only on its actual domain.
-/

namespace Semantics.Initial

open RzkCore

universe u v w

structure Operations where
  V : Type u
  Point : Type v
  mem : V → V → Prop
  univ : Nat → V
  unitType : V
  star : V
  pi : V → (V → V) → V
  sigma : V → (V → V) → V
  lam : V → (V → V) → V
  app : V → V → V
  pair : V → V → V
  fst : V → V
  snd : V → V
  path : V → V → V → V
  refl : V → V
  ordinary : (V → V) → Prop
  shaped : (Point → V) → Prop
  admissible : (V → V → V) → Prop
  elim : V → V → (V → V → V) → V → V → V → V
  inside : Cube → Point → Prop
  prod : (Point → Prop) → (Point → V) → V
  abstractShape : (Point → Prop) → (Point → V) → V
  atPoint : V → Point → V
  restrict : V → Prop → V → V
  glue : Prop → V → Prop → V → V

namespace Operations

variable (D : Operations)

abbrev Code (i : Nat) (A : D.V) := D.mem A (D.univ i)
abbrev Family (A : D.V) (B : D.V → D.V) (i : Nat) :=
  D.ordinary B ∧ ∀ x, D.mem x A → D.Code i (B x)
abbrev Body (A : D.V) (B f : D.V → D.V) :=
  D.ordinary f ∧ ∀ x, D.mem x A → D.mem (f x) (B x)
abbrev On (P : D.Point → Prop) (B : D.Point → D.V) (i : Nat) :=
  D.shaped B ∧ ∀ r, P r → D.Code i (B r)
abbrev Local (P : D.Point → Prop) (B f : D.Point → D.V) :=
  D.shaped f ∧ ∀ r, P r → D.mem (f r) (B r)
abbrev Motive (A a : D.V) (B : D.V → D.V → D.V) (k : Nat) :=
  D.admissible B ∧ ∀ y p, D.mem y A → D.mem p (D.path A a y) → D.Code k (B y p)

/-- These laws quantify over values, without reference to raw expressions,
typing derivations, interpretation success or validity. -/
structure Laws (height : Nat) : Prop where
  lower {i} : i + 1 < height → D.Code (i + 1) (D.univ i)
  lift {i j A} : D.Code i A → i ≤ j → j < height → D.Code j A
  unitSmall : 0 < height → D.Code 0 D.unitType
  unitMem : D.mem D.star D.unitType
  unitUnique {t} : D.mem t D.unitType → t = D.star
  piSmall {i k A B} : D.Code i A → D.Family A B k → D.Code (Nat.max i k) (D.pi A B)
  piExt {A B C} : (∀ x, D.mem x A → B x = C x) → D.pi A B = D.pi A C
  introPi {i k A B f} : D.Code i A → D.Family A B k → D.Body A B f →
    D.mem (D.lam A f) (D.pi A B)
  applyPi {A B f a} : D.mem f (D.pi A B) → D.mem a A → D.mem (D.app f a) (B a)
  beta {i k A B f a} : D.Code i A → D.Family A B k → D.Body A B f → D.mem a A →
    D.app (D.lam A f) a = f a
  lamExt {A f g} : (∀ x, D.mem x A → f x = g x) → D.lam A f = D.lam A g
  sigmaSmall {i k A B} : D.Code i A → D.Family A B k → D.Code (Nat.max i k) (D.sigma A B)
  sigmaExt {A B C} : (∀ x, D.mem x A → B x = C x) → D.sigma A B = D.sigma A C
  pairMem {i k A B a b} : D.Code i A → D.Family A B k → D.mem a A → D.mem b (B a) →
    D.mem (D.pair a b) (D.sigma A B)
  first {A B p} : D.mem p (D.sigma A B) → D.mem (D.fst p) A
  second {A B p} : D.mem p (D.sigma A B) → D.mem (D.snd p) (B (D.fst p))
  firstBeta {A B a b} : D.mem (D.pair a b) (D.sigma A B) → D.fst (D.pair a b) = a
  secondBeta {A B a b} : D.mem (D.pair a b) (D.sigma A B) → D.snd (D.pair a b) = b
  pathSmall {i A a y} : D.Code i A → D.mem a A → D.mem y A → D.Code i (D.path A a y)
  reflexive {i A a} : D.Code i A → D.mem a A → D.mem (D.refl a) (D.path A a a)
  inductionPath {i k A a B d y p} : D.Code i A → D.mem a A → D.Motive A a B k →
    D.mem d (B a (D.refl a)) → D.mem y A → D.mem p (D.path A a y) →
    D.mem (D.elim A a B d y p) (B y p)
  computePath {i k A a B d} : D.Code i A → D.mem a A → D.Motive A a B k →
    D.mem d (B a (D.refl a)) → D.elim A a B d a (D.refl a) = d
  prodSmall {i P B} : i < height → D.On P B i → D.Code i (D.prod P B)
  prodExt {P B C} : (∀ r, P r → B r = C r) → D.prod P B = D.prod P C
  introShape {i P B f} : i < height → D.On P B i → D.Local P B f →
    D.mem (D.abstractShape P f) (D.prod P B)
  applyShape {P B f r} : D.mem f (D.prod P B) → P r → D.mem (D.atPoint f r) (B r)
  shapeBeta {i P B f r} : i < height → D.On P B i → D.Local P B f → P r →
    D.atPoint (D.abstractShape P f) r = f r
  restrictSmall {i A φ a} : D.Code i A → (φ → D.mem a A) → D.Code i (D.restrict A φ a)
  restrictMem {t A φ a} : D.mem t (D.restrict A φ a) ↔ D.mem t A ∧ (φ → t = a)
  restrictExt {A φ a b} : (φ → a = b) → D.restrict A φ a = D.restrict A φ b
  glueMem {A φ ψ a b} : (φ → D.mem a A) → (ψ → D.mem b A) →
    (φ → ψ → a = b) → φ ∨ ψ → D.mem (D.glue φ a ψ b) A
  glueLeft {A φ ψ a b} : D.mem (D.glue φ a ψ b) A → φ → D.glue φ a ψ b = a
  glueRight {A φ ψ a b} : D.mem (D.glue φ a ψ b) A → ψ → D.glue φ a ψ b = b

end Operations

/-- Evaluation may totalize junk syntax. Only a satisfying assignment
can be used for lookup. An empty face has no satisfying assignments. -/
structure Evaluation (D : Operations) (L : UniverseLimits) where
  Env : Type w
  sat : Context → Env → Prop
  val : Env → Expr → D.V
  put : Env → D.V → Env
  add : Env → D.Point → Env
  holds : Env → Tope → Prop
  point : Env → CubeTerm → D.Point
  lookup {Γ ρ i A} : sat Γ ρ → Γ.types[i]? = some (.id, A) →
    D.mem (val ρ (.var i)) (val ρ (A.renameTerm (· + (i + 1))))
  extend {Γ ρ x A} : sat Γ ρ → D.mem x (val ρ A) → sat (Γ.withTerm A) (put ρ x)
  face {Γ ρ φ} : sat Γ ρ → holds ρ φ → sat (Γ.withFace φ) ρ
  guard {Γ ρ r J φ} : sat Γ ρ → D.inside J r ∧ holds (add ρ r) φ →
    sat (Γ.withCubeGuard J φ) (add ρ r)
  sorted {Γ ρ r J} : sat Γ ρ → CubeTyping Γ.cubes r J → D.inside J (point ρ r)
  entails {Γ ρ φ} : sat Γ ρ → TopeEntails Γ.cubes Γ.topes φ → holds ρ φ
  empty {ρ} : ¬holds ρ .bot
  cover {ρ φ ψ} : holds ρ (.disj φ ψ) → holds ρ φ ∨ holds ρ ψ
  newest (ρ : Env) (x : D.V) : val (put ρ x) (.var 0) = x
  weaken (ρ : Env) (x : D.V) (t : Expr) : val (put ρ x) (t.renameTerm Nat.succ) = val ρ t
  single (ρ : Env) (Ξ : CubeCtx) (a : Expr) (B : Expr) :
    val ρ (B.substTerm Ξ (.single a)) = val (put ρ (val ρ a)) B
  pathSub (ρ : Env) (Ξ : CubeCtx) (a : Expr) (p : Expr) (B : Expr) : val ρ (B.substTerm Ξ (.forPath a p)) =
    val (put (put ρ (val ρ a)) (val ρ p)) B
  cubeSub (ρ : Env) {Ξ r J} (s : CubeTyping Ξ r J) (B : Expr) :
    val ρ (B.substCube (.single s)) = val (add ρ (point ρ r)) B
  guardSub (ρ : Env) {Ξ r J} (s : CubeTyping Ξ r J) (φ : Tope) :
    holds ρ (φ.subst (.single s)) ↔ holds (add ρ (point ρ r)) φ
  universeVal (ρ : Env) (l : Level) : val ρ (.univ l) = D.univ (l.eval L.valuation)
  unitTypeVal (ρ : Env) : val ρ .unitType = D.unitType
  starVal (ρ : Env) : val ρ .unit = D.star
  piVal (ρ : Env) (A : Expr) (B : Expr) : val ρ (.pi A B) = D.pi (val ρ A) (fun x => val (put ρ x) B)
  lamVal (ρ : Env) (A : Expr) (f : Expr) : val ρ (.lam A f) = D.lam (val ρ A) (fun x => val (put ρ x) f)
  appVal (ρ : Env) (f : Expr) (a : Expr) : val ρ (.app f a) = D.app (val ρ f) (val ρ a)
  sigmaVal (ρ : Env) (A : Expr) (B : Expr) : val ρ (.sigma A B) = D.sigma (val ρ A) (fun x => val (put ρ x) B)
  pairVal (ρ : Env) (a : Expr) (b : Expr) : val ρ (.pair a b) = D.pair (val ρ a) (val ρ b)
  fstVal (ρ : Env) (p : Expr) : val ρ (.fst p) = D.fst (val ρ p)
  sndVal (ρ : Env) (p : Expr) : val ρ (.snd p) = D.snd (val ρ p)
  pathVal (ρ : Env) (A : Expr) (a : Expr) (y : Expr) :
    val ρ (.id A a y) = D.path (val ρ A) (val ρ a) (val ρ y)
  reflVal (ρ : Env) (a : Expr) : val ρ (.refl a) = D.refl (val ρ a)
  family (ρ : Env) (B : Expr) : D.ordinary (fun x => val (put ρ x) B)
  shapeFamily (ρ : Env) (B : Expr) : D.shaped (fun r => val (add ρ r) B)
  motive (ρ : Env) (B : Expr) : D.admissible (fun y p => val (put (put ρ y) p) B)
  elimVal (ρ : Env) (A : Expr) (a : Expr) (B : Expr) (d : Expr) (y : Expr) (p : Expr) :
    val ρ (.idElim A a B d y p) =
    D.elim (val ρ A) (val ρ a) (fun x q => val (put (put ρ x) q) B)
      (val ρ d) (val ρ y) (val ρ p)
  prodVal (ρ : Env) (J : Cube) (φ : Tope) (B : Expr) : val ρ (.shapePi J φ B) =
    D.prod (fun r => D.inside J r ∧ holds (add ρ r) φ) (fun r => val (add ρ r) B)
  absVal (ρ : Env) (J : Cube) (φ : Tope) (f : Expr) : val ρ (.shapeLam J φ f) =
    D.abstractShape (fun r => D.inside J r ∧ holds (add ρ r) φ) (fun r => val (add ρ r) f)
  atVal (ρ : Env) (f : Expr) (r : CubeTerm) : val ρ (.shapeApp f r) = D.atPoint (val ρ f) (point ρ r)
  restrictVal (ρ : Env) (A : Expr) (φ : Tope) (a : Expr) :
    val ρ (.restrict A φ a) = D.restrict (val ρ A) (holds ρ φ) (val ρ a)
  coerceVal (ρ : Env) (A : Expr) (B : Expr) (t : Expr) : val ρ (.coerce (.lam A (.var 0)) B t) = val ρ t
  glueVal (ρ : Env) (φ : Tope) (a : Expr) (ψ : Tope) (b : Expr) :
    val ρ (.recOr φ a ψ b) = D.glue (holds ρ φ) (val ρ a) (holds ρ ψ) (val ρ b)

end Semantics.Initial
