import RzkCore.TermSubstitution
import RzkCore.UniverseBounds

/-!
# Declarative Judgments & Certifying Checker Contract

The trusted fragment checks contexts, universe formation, variables,
shape functions, and cumulativity for a fixed level valuation and stack
height. Membership in a universe is a typing judgment. Cumulativity
raises its classifier. Further type formers and conversion rules in #5
must supply their own premises at these same bounds.
-/

namespace RzkCore

/-- Judgment forms of Stratified Rzk Core. -/
inductive Judgment where
  | isType (ctx : Context) (A : Expr) (l : Level)
  | hasType (ctx : Context) (t A : Expr)
  | convType (ctx : Context) (A B : Expr)
  | convTerm (ctx : Context) (t u A : Expr)
  /-- Proof-relevant coercive subtyping `ctx ⊢ A ≤_c B` (CCTT interface). -/
  | subType (ctx : Context) (A B c : Expr)
  deriving Repr, DecidableEq

/-- The scoped level variables, a fixed valuation, and finite stack height of a derivation. -/
structure UniverseLimits where
  arity : Nat
  valuation : Nat → Nat
  height : Nat

/-- A level expression denotes an available classifier. -/
def UniverseLimits.Allows (limits : UniverseLimits) (l : Level) : Prop :=
  l.WellScoped limits.arity ∧ l.eval limits.valuation < limits.height

/-- The principal level of a type in the initial universe fragment. A variable is a type
at level `l` when its declaration has the universe annotation `U_l`. -/
inductive PrincipalLevel (Γ : TyCtx) : Expr → Level → Prop where
  | univ (l : Level) : PrincipalLevel Γ (.univ l) (.succ l)
  | var {i : Nat} {l : Level} :
      Γ[i]? = some (.id, .univ l) → PrincipalLevel Γ (.var i) l

/-- A type can use its principal classifier or a higher classifier within the stack. -/
def UniverseType (limits : UniverseLimits) (Γ : TyCtx) (A : Expr) (l : Level) : Prop :=
  ∃ k, PrincipalLevel Γ A k ∧ limits.Allows k ∧ limits.Allows l ∧
    k.eval limits.valuation ≤ l.eval limits.valuation

/-- A principal classifier supplies a type at its own level. -/
theorem PrincipalLevel.universeType {limits : UniverseLimits} {Γ : TyCtx} {A : Expr} {l : Level}
    (h : PrincipalLevel Γ A l) (hl : limits.Allows l) : UniverseType limits Γ A l :=
  ⟨l, h, hl, hl, Nat.le_refl _⟩

/-- Cumulativity retains the principal classifier and checks the new classifier's bound. -/
theorem UniverseType.lift {limits : UniverseLimits} {Γ : TyCtx} {A : Expr} {l j : Level}
    (h : UniverseType limits Γ A l) (hj : limits.Allows j)
    (hle : l.eval limits.valuation ≤ j.eval limits.valuation) : UniverseType limits Γ A j := by
  obtain ⟨k, hk, hbound, _, hkl⟩ := h
  exact ⟨k, hk, hbound, hj, Nat.le_trans hkl hle⟩

/-- Each telescope annotation must be a type over its older entries. The initial fragment
admits ordinary binders. Modal binders require their own lock and typing rules. -/
inductive CheckedTelescope (limits : UniverseLimits) : TyCtx → Prop where
  | nil : CheckedTelescope limits []
  | cons {Γ : TyCtx} {A : Expr} {l : Level} :
      CheckedTelescope limits Γ → UniverseType limits Γ A l → CheckedTelescope limits ((.id, A) :: Γ)

/-- Cube sorts are intrinsically scoped. Check the tope formulas and type the telescope. -/
def CheckedContext (limits : UniverseLimits) (ctx : Context) : Prop :=
  ctx.topes.all (Tope.checkScope ctx.cubes) = true ∧ CheckedTelescope limits ctx.types

/-- Enter a shape binder and assume its guard. Old topes and ordinary
annotations are weakened along the new cube variable. -/
def Context.withCubeGuard (ctx : Context) (J : Cube) (guard : Tope) : Context :=
  let extended := ctx.substCube (CubeSubst.weaken J ctx.cubes)
  { extended with topes := guard :: extended.topes }

/-- Bounded judgments in the initial universe fragment, with the existing subtyping forms. -/
inductive Derivable (limits : UniverseLimits) : Judgment → Prop where
  | typeForm {ctx : Context} {A : Expr} {l : Level} :
      CheckedContext limits ctx → UniverseType limits ctx.types A l →
      Derivable limits (.isType ctx A l)
  | universeMember {ctx : Context} {A : Expr} {l : Level} :
      CheckedContext limits ctx → UniverseType limits ctx.types A l →
      Derivable limits (.hasType ctx A (.univ l))
  /-- Cumulativity of the classifier of a term, including a term produced by shape application. -/
  | memberLift {ctx : Context} {t : Expr} {l j : Level} :
      Derivable limits (.hasType ctx t (.univ l)) →
      limits.Allows j → l.eval limits.valuation ≤ j.eval limits.valuation →
      Derivable limits (.hasType ctx t (.univ j))
  /-- Move the annotation from the variable's older prefix into the full telescope. -/
  | var {ctx : Context} {i : Nat} {A : Expr} :
      CheckedContext limits ctx → ctx.types[i]? = some (.id, A) →
      Derivable limits (.hasType ctx (.var i) (A.renameTerm (fun j => j + (i + 1))))
  /-- A shape function has the level of its family on the guarded cube. -/
  | shapeForm {ctx : Context} {J : Cube} {guard : Tope} {A : Expr} {l : Level} :
      CheckedContext limits ctx →
      Derivable limits (.isType (ctx.withCubeGuard J guard) A l) →
      Derivable limits (.isType ctx (.shapePi J guard A) l)
  | shapeLam {ctx : Context} {J : Cube} {guard : Tope} {A body : Expr} {l : Level} :
      CheckedContext limits ctx →
      Derivable limits (.isType (ctx.withCubeGuard J guard) A l) →
      Derivable limits (.hasType (ctx.withCubeGuard J guard) body A) →
      Derivable limits (.hasType ctx (.shapeLam J guard body) (.shapePi J guard A))
  /-- Application needs a point of the cube and a proof of its instantiated guard. -/
  | shapeApp {ctx : Context} {J : Cube} {guard : Tope} {A f : Expr} {arg : CubeTerm}
      (sorted : CubeTyping ctx.cubes arg J) :
      Derivable limits (.hasType ctx f (.shapePi J guard A)) →
      TopeEntails ctx.cubes ctx.topes (guard.subst (CubeSubst.single sorted)) →
      Derivable limits (.hasType ctx (.shapeApp f arg) (A.substCube (CubeSubst.single sorted)))
  /-- Shape computation uses the same guard and substituted type as application. -/
  | shapeBeta {ctx : Context} {J : Cube} {guard : Tope} {A body : Expr} {l : Level} {arg : CubeTerm}
      (sorted : CubeTyping ctx.cubes arg J) :
      CheckedContext limits ctx →
      Derivable limits (.isType (ctx.withCubeGuard J guard) A l) →
      Derivable limits (.hasType (ctx.withCubeGuard J guard) body A) →
      TopeEntails ctx.cubes ctx.topes (guard.subst (CubeSubst.single sorted)) →
      Derivable limits (.convTerm ctx (.shapeApp (.shapeLam J guard body) arg)
        (body.substCube (CubeSubst.single sorted)) (A.substCube (CubeSubst.single sorted)))
  | subRefl {ctx : Context} {A : Expr} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.subType ctx A A (.lam A (.var 0)))
  | restrictForget {ctx : Context} {A a : Expr} {φ : Tope} {l : Level} :
      Derivable limits (.isType ctx (.restrict A φ a) l) →
      Derivable limits (.subType ctx (.restrict A φ a) A (.lam (.restrict A φ a) (.var 0)))

/-- Form `U_l` at the successor classifier in a checked context. -/
theorem Derivable.univForm {limits : UniverseLimits} {ctx : Context} {l : Level}
    (hctx : CheckedContext limits ctx) (h : limits.Allows (.succ l)) :
    Derivable limits (.isType ctx (.univ l) (.succ l)) :=
  .typeForm hctx ((PrincipalLevel.univ l).universeType h)

private theorem Derivable.liftTypeAux {limits : UniverseLimits} {judgment : Judgment}
    (h : Derivable limits judgment) :
    match judgment with
    | .isType ctx A l => ∀ j, limits.Allows j →
        l.eval limits.valuation ≤ j.eval limits.valuation → Derivable limits (.isType ctx A j)
    | _ => True := by
  induction h
  case typeForm hctx htype =>
    intro _ hj hle
    exact .typeForm hctx (htype.lift hj hle)
  case shapeForm hctx _ ih =>
    intro j hj hle
    exact .shapeForm hctx (ih j hj hle)
  all_goals trivial

/-- Formation is stable under raising the result classifier. -/
theorem Derivable.liftType {limits : UniverseLimits} {ctx : Context} {A : Expr} {l j : Level}
    (h : Derivable limits (.isType ctx A l)) (hj : limits.Allows j)
    (hle : l.eval limits.valuation ≤ j.eval limits.valuation) :
    Derivable limits (.isType ctx A j) :=
  h.liftTypeAux j hj hle

/-- Contract for a certifying checker targeting `Derivable`. -/
structure CertifyingChecker (limits : UniverseLimits) (Cert : Type) where
  verify : Judgment → Cert → Bool
  sound : ∀ {j : Judgment} {c : Cert}, verify j c = true → Derivable limits j

end RzkCore
